//! Channel operations and SFFI functions.
//!
//! Channels provide multi-producer, single-consumer communication between
//! actors or async tasks.

use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, SyncSender, TryRecvError, TrySendError};
use std::sync::{Arc, Mutex};
use std::time::Duration;

use super::collections::{
    array_new_from_packed_bytes, array_new_from_packed_u64, free_transient_heap, rt_array_new, rt_array_push,
    rt_string_new, rt_tuple_new, rt_tuple_set, RuntimeArray, RuntimeString, RuntimeTuple,
};
use super::core::RuntimeValue;
use super::dict::{dict_ordered_entries, rt_dict_new, rt_dict_set, RuntimeDict};
use super::heap::{
    gc_flags, register_heap_ptr, registered_heap_type, unregister_heap_ptr_checked, with_typed_ptr, HeapFloat,
    HeapHeader, HeapInt, HeapObjectType, HeapUInt, HeapUnit,
};
use super::objects::{
    enum_new_with_flags, enum_payload_is_raw_f64, rt_object_field_set, rt_object_new, RuntimeEnum, RuntimeObject,
    RT_ENUM_FLAG_NONE_VARIANT, RT_ENUM_FLAG_RAW_F64_PAYLOAD,
};

/// Semantic `RuntimeEnum.header.reserved` bits preserved across wire transfer.
/// Sender-lifetime bits (`HEAP_FLAG_SCOPE_OWNED`, `RT_ENUM_FLAG_PER_CALL_OPTION`)
/// are stripped on encode and rejected if forged on wire decode.
const WIRE_ENUM_FLAGS_MASK: u16 = RT_ENUM_FLAG_RAW_F64_PAYLOAD | RT_ENUM_FLAG_NONE_VARIANT;
use super::transfer::{RuntimeEncodedCopy, RuntimeTransferEnvelopeV1, RuntimeTransferPacket, TransferDomain};
use super::value_struct_layout::{
    alloc_value_struct_raw, lookup_raw_value_struct_info, lookup_value_struct, read_struct_u64, rt_struct_type_id_of,
    unpack_struct_layout_field_kind, write_struct_u64, ValueStructFieldKind, RT_SFIELD_AUTO, RT_SFIELD_BOOL,
    RT_SFIELD_F32, RT_SFIELD_F64, RT_SFIELD_RAW64, RT_SFIELD_TAGGED, RT_STRUCT_LAYOUT_HAS_VTABLE_BIT,
};

const DEFAULT_CHANNEL_CAPACITY: usize = 256;
const MAX_BOUNDED_CHANNEL_CAPACITY: i64 = 1_073_741_824;
const MAX_CHANNEL_GRAPH_DEPTH: usize = 64;
const MAX_CHANNEL_GRAPH_NODES: usize = 1_000_000;
const MAX_CHANNEL_GRAPH_BYTES: usize = 64 * 1024 * 1024;

/// Authoritative checked-send status codes matching `src/runtime/runtime_native.c`
/// and `ChannelSendStatus` in `src/lib/nogc_sync_mut/concurrent/channel.spl`.
pub const CHANNEL_SEND_CLOSED: i64 = 0;
pub const CHANNEL_SEND_ACCEPTED: i64 = 1;
pub const CHANNEL_SEND_FULL: i64 = 2;
pub const CHANNEL_SEND_UNSUPPORTED_TRANSFER: i64 = 3;

pub const CHANNEL_RECV_CLOSED: i64 = 0;
pub const CHANNEL_RECV_PRESENT: i64 = 1;
pub const CHANNEL_RECV_EMPTY: i64 = 2;

// ============================================================================
// Channel Types
// ============================================================================

struct ChannelGraphBudget {
    remaining_nodes: usize,
    remaining_bytes: usize,
}

impl ChannelGraphBudget {
    fn new() -> Self {
        Self {
            remaining_nodes: MAX_CHANNEL_GRAPH_NODES,
            remaining_bytes: MAX_CHANNEL_GRAPH_BYTES,
        }
    }

    fn take_node(&mut self) -> bool {
        if self.remaining_nodes == 0 {
            return false;
        }
        self.remaining_nodes -= 1;
        true
    }

    fn take_bytes(&mut self, bytes: usize) -> bool {
        if bytes > self.remaining_bytes {
            return false;
        }
        self.remaining_bytes -= bytes;
        true
    }
}

enum EncodedEnumPayload {
    RawF64(u64),
    Value(Box<ChannelGraphNode>),
}

/// Pure-Rust owned snapshot of a transferable value graph.
///
/// Contains no process-local heap pointers for mutable data: mutating or
/// freeing the sender's containers after `send()` cannot race with or corrupt
/// the receiver, and dropping an unconsumed packet frees all Rust storage
/// without leaking Simple heap objects.
enum ChannelGraphNode {
    Inline(u64),
    Float(u64),
    UInt(u64),
    Int(i64),
    String(Vec<u8>),
    Unit {
        type_id: u64,
        inner: Box<ChannelGraphNode>,
    },
    ByteArray(Vec<u8>),
    WordArray {
        words: Vec<u64>,
        flags: u8,
    },
    Array(Vec<ChannelGraphNode>),
    Tuple(Vec<ChannelGraphNode>),
    Dict(Vec<(ChannelGraphNode, ChannelGraphNode)>),
    Object {
        class_id: u32,
        fields: Vec<ChannelGraphNode>,
    },
    Enum {
        enum_id: u32,
        discriminant: u32,
        flags: u16,
        payload: EncodedEnumPayload,
    },
    ValueStruct {
        nominal_type_id: i64,
        layout_desc: u64,
        raw_bytes: Vec<u8>,
        tagged_fields: Vec<(u32, ChannelGraphNode)>,
    },
    ChannelHandle {
        raw: u64,
        channel_id: u64,
    },
}

struct MaterializedRollback {
    heap_values: Vec<RuntimeValue>,
    struct_ptrs: Vec<*mut u8>,
}

impl MaterializedRollback {
    fn new() -> Self {
        Self {
            heap_values: Vec::new(),
            struct_ptrs: Vec::new(),
        }
    }

    fn rollback(self) {
        // Free parent containers before children so container slot releases run
        // while child headers are still registered, and release any materialized
        // Cranelift value-struct blocks via `rt_free`.
        for rv in self.heap_values {
            free_transient_heap(rv);
        }
        for ptr in self.struct_ptrs {
            super::sffi::memory::rt_free(ptr);
        }
    }
}

struct RuntimeChannelGraph {
    envelope: RuntimeTransferEnvelopeV1,
    root: ChannelGraphNode,
}

impl RuntimeChannelGraph {
    fn from_value(
        value: RuntimeValue,
        source_domain: TransferDomain,
        target_domain: TransferDomain,
    ) -> Option<Self> {
        if matches!(target_domain, TransferDomain::Device | TransferDomain::Remote) {
            return None;
        }
        let mut visiting = HashSet::new();
        let mut budget = ChannelGraphBudget::new();
        let root = encode_graph_node(value, 0, &mut visiting, &mut budget)?;
        let envelope = RuntimeTransferEnvelopeV1::encoded_copy(source_domain, target_domain)?;
        Some(Self { envelope, root })
    }

    fn materialize_for_target(&self, target: TransferDomain) -> Option<RuntimeValue> {
        if self.envelope.target_domain() != target {
            return None;
        }
        let mut rollback = MaterializedRollback::new();
        match materialize_graph_node(&self.root, &mut rollback) {
            Some(value) => Some(value),
            None => {
                rollback.rollback();
                None
            }
        }
    }
}

const ACTOR_GRAPH_MAGIC: [u8; 8] = *b"GGRAPHV1";
const ACTOR_GRAPH_HEADER_LEN: usize = super::transfer::TRANSFER_ENVELOPE_LEN + 8 + 8;

fn actor_graph_checksum(payload: &[u8]) -> u64 {
    let mut hash = 0xcbf29ce484222325u64;
    for byte in payload {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    hash
}

fn write_u32_len(out: &mut Vec<u8>, len: usize) -> Option<()> {
    let n = u32::try_from(len).ok()?;
    out.extend_from_slice(&n.to_le_bytes());
    Some(())
}

fn encode_graph_node_wire(node: &ChannelGraphNode, out: &mut Vec<u8>, depth: usize) -> Option<()> {
    if depth > MAX_CHANNEL_GRAPH_DEPTH || out.len() > MAX_CHANNEL_GRAPH_BYTES {
        return None;
    }
    match node {
        ChannelGraphNode::Inline(bits) => {
            out.push(1);
            out.extend_from_slice(&bits.to_le_bytes());
        }
        ChannelGraphNode::Float(bits) => {
            out.push(2);
            out.extend_from_slice(&bits.to_le_bytes());
        }
        ChannelGraphNode::UInt(v) => {
            out.push(3);
            out.extend_from_slice(&v.to_le_bytes());
        }
        ChannelGraphNode::Int(v) => {
            out.push(4);
            out.extend_from_slice(&v.to_le_bytes());
        }
        ChannelGraphNode::String(bytes) => {
            out.push(5);
            write_u32_len(out, bytes.len())?;
            out.extend_from_slice(bytes);
        }
        ChannelGraphNode::Unit { type_id, inner } => {
            out.push(6);
            out.extend_from_slice(&type_id.to_le_bytes());
            encode_graph_node_wire(inner, out, depth + 1)?;
        }
        ChannelGraphNode::ByteArray(bytes) => {
            out.push(7);
            write_u32_len(out, bytes.len())?;
            out.extend_from_slice(bytes);
        }
        ChannelGraphNode::WordArray { words, flags } => {
            out.push(8);
            out.push(*flags);
            write_u32_len(out, words.len())?;
            for w in words {
                out.extend_from_slice(&w.to_le_bytes());
            }
        }
        ChannelGraphNode::Array(elems) => {
            out.push(9);
            write_u32_len(out, elems.len())?;
            for e in elems {
                encode_graph_node_wire(e, out, depth + 1)?;
            }
        }
        ChannelGraphNode::Tuple(elems) => {
            out.push(10);
            write_u32_len(out, elems.len())?;
            for e in elems {
                encode_graph_node_wire(e, out, depth + 1)?;
            }
        }
        ChannelGraphNode::Dict(entries) => {
            out.push(11);
            write_u32_len(out, entries.len())?;
            for (k, v) in entries {
                encode_graph_node_wire(k, out, depth + 1)?;
                encode_graph_node_wire(v, out, depth + 1)?;
            }
        }
        ChannelGraphNode::Object { class_id, fields } => {
            out.push(12);
            out.extend_from_slice(&class_id.to_le_bytes());
            write_u32_len(out, fields.len())?;
            for f in fields {
                encode_graph_node_wire(f, out, depth + 1)?;
            }
        }
        ChannelGraphNode::Enum {
            enum_id,
            discriminant,
            flags,
            payload,
        } => {
            if (*flags & !WIRE_ENUM_FLAGS_MASK) != 0 {
                return None;
            }
            out.push(13);
            out.extend_from_slice(&enum_id.to_le_bytes());
            out.extend_from_slice(&discriminant.to_le_bytes());
            out.extend_from_slice(&flags.to_le_bytes());
            match payload {
                EncodedEnumPayload::RawF64(bits) => {
                    if (*flags & RT_ENUM_FLAG_RAW_F64_PAYLOAD) == 0 {
                        return None;
                    }
                    out.push(0);
                    out.extend_from_slice(&bits.to_le_bytes());
                }
                EncodedEnumPayload::Value(inner) => {
                    if (*flags & RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0 {
                        return None;
                    }
                    out.push(1);
                    encode_graph_node_wire(inner, out, depth + 1)?;
                }
            }
        }
        ChannelGraphNode::ValueStruct {
            nominal_type_id,
            layout_desc,
            raw_bytes,
            tagged_fields,
        } => {
            if (*layout_desc & RT_STRUCT_LAYOUT_HAS_VTABLE_BIT) != 0
                || raw_bytes.len() < 8
                || raw_bytes.len() % 8 != 0
            {
                return None;
            }
            out.push(14);
            out.extend_from_slice(&nominal_type_id.to_le_bytes());
            out.extend_from_slice(&layout_desc.to_le_bytes());
            write_u32_len(out, raw_bytes.len())?;
            out.extend_from_slice(raw_bytes);
            write_u32_len(out, tagged_fields.len())?;
            for (off, field_node) in tagged_fields {
                out.extend_from_slice(&off.to_le_bytes());
                encode_graph_node_wire(field_node, out, depth + 1)?;
            }
        }
        ChannelGraphNode::ChannelHandle { raw, channel_id } => {
            out.push(15);
            out.extend_from_slice(&raw.to_le_bytes());
            out.extend_from_slice(&channel_id.to_le_bytes());
        }
    }
    (out.len() <= MAX_CHANNEL_GRAPH_BYTES).then_some(())
}

struct WireReader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> WireReader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.pos.checked_add(n)?;
        if end > self.data.len() {
            return None;
        }
        let slice = &self.data[self.pos..end];
        self.pos = end;
        Some(slice)
    }
    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    fn u16(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes(self.take(2)?.try_into().ok()?))
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn i64(&mut self) -> Option<i64> {
        Some(i64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
}

fn decode_graph_node_wire(
    reader: &mut WireReader<'_>,
    depth: usize,
    budget: &mut ChannelGraphBudget,
) -> Option<ChannelGraphNode> {
    if depth > MAX_CHANNEL_GRAPH_DEPTH || !budget.take_node() {
        return None;
    }
    match reader.u8()? {
        1 => Some(ChannelGraphNode::Inline(reader.u64()?)),
        2 => Some(ChannelGraphNode::Float(reader.u64()?)),
        3 => Some(ChannelGraphNode::UInt(reader.u64()?)),
        4 => Some(ChannelGraphNode::Int(reader.i64()?)),
        5 => {
            let len = reader.u32()? as usize;
            if !budget.take_bytes(len) {
                return None;
            }
            Some(ChannelGraphNode::String(reader.take(len)?.to_vec()))
        }
        6 => {
            let type_id = reader.u64()?;
            let inner = decode_graph_node_wire(reader, depth + 1, budget)?;
            Some(ChannelGraphNode::Unit {
                type_id,
                inner: Box::new(inner),
            })
        }
        7 => {
            let len = reader.u32()? as usize;
            if !budget.take_bytes(len) {
                return None;
            }
            Some(ChannelGraphNode::ByteArray(reader.take(len)?.to_vec()))
        }
        8 => {
            let flags = reader.u8()?;
            let len = reader.u32()? as usize;
            let byte_len = len.checked_mul(std::mem::size_of::<u64>())?;
            if !budget.take_bytes(byte_len) {
                return None;
            }
            let mut words = Vec::with_capacity(len);
            for _ in 0..len {
                words.push(reader.u64()?);
            }
            Some(ChannelGraphNode::WordArray { words, flags })
        }
        9 => {
            let len = reader.u32()? as usize;
            if len > budget.remaining_nodes {
                return None;
            }
            let mut elems = Vec::with_capacity(len);
            for _ in 0..len {
                elems.push(decode_graph_node_wire(reader, depth + 1, budget)?);
            }
            Some(ChannelGraphNode::Array(elems))
        }
        10 => {
            let len = reader.u32()? as usize;
            if len > budget.remaining_nodes {
                return None;
            }
            let mut elems = Vec::with_capacity(len);
            for _ in 0..len {
                elems.push(decode_graph_node_wire(reader, depth + 1, budget)?);
            }
            Some(ChannelGraphNode::Tuple(elems))
        }
        11 => {
            let len = reader.u32()? as usize;
            if len.saturating_mul(2) > budget.remaining_nodes {
                return None;
            }
            let mut entries = Vec::with_capacity(len);
            for _ in 0..len {
                let k = decode_graph_node_wire(reader, depth + 1, budget)?;
                let v = decode_graph_node_wire(reader, depth + 1, budget)?;
                entries.push((k, v));
            }
            Some(ChannelGraphNode::Dict(entries))
        }
        12 => {
            let class_id = reader.u32()?;
            let len = reader.u32()? as usize;
            if len > budget.remaining_nodes {
                return None;
            }
            let mut fields = Vec::with_capacity(len);
            for _ in 0..len {
                fields.push(decode_graph_node_wire(reader, depth + 1, budget)?);
            }
            Some(ChannelGraphNode::Object { class_id, fields })
        }
        13 => {
            let enum_id = reader.u32()?;
            let discriminant = reader.u32()?;
            let flags = reader.u16()?;
            if (flags & !WIRE_ENUM_FLAGS_MASK) != 0 {
                return None;
            }
            let payload = match reader.u8()? {
                0 => {
                    if (flags & RT_ENUM_FLAG_RAW_F64_PAYLOAD) == 0 {
                        return None;
                    }
                    EncodedEnumPayload::RawF64(reader.u64()?)
                }
                1 => {
                    if (flags & RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0 {
                        return None;
                    }
                    EncodedEnumPayload::Value(Box::new(decode_graph_node_wire(reader, depth + 1, budget)?))
                }
                _ => return None,
            };
            Some(ChannelGraphNode::Enum {
                enum_id,
                discriminant,
                flags,
                payload,
            })
        }
        14 => {
            let nominal_type_id = reader.i64()?;
            let layout_desc = reader.u64()?;
            if (layout_desc & RT_STRUCT_LAYOUT_HAS_VTABLE_BIT) != 0 {
                return None;
            }
            let raw_len = reader.u32()? as usize;
            if raw_len < 8 || raw_len % 8 != 0 || !budget.take_bytes(raw_len) {
                return None;
            }
            let raw_bytes = reader.take(raw_len)?.to_vec();
            let field_len = reader.u32()? as usize;
            if field_len > budget.remaining_nodes {
                return None;
            }
            let mut tagged_fields = Vec::with_capacity(field_len);
            let mut covered_words = HashSet::with_capacity(field_len);
            for _ in 0..field_len {
                let off = reader.u32()?;
                let off_usize = off as usize;
                if off % 8 != 0 || off_usize.checked_add(8).is_none_or(|end| end > raw_len) {
                    return None;
                }
                if !covered_words.insert(off_usize / 8) {
                    return None;
                }
                let f = decode_graph_node_wire(reader, depth + 1, budget)?;
                tagged_fields.push((off, f));
            }
            let word_count = raw_len / 8;
            for w_idx in 0..word_count {
                if covered_words.contains(&w_idx) {
                    continue;
                }
                match unpack_struct_layout_field_kind(layout_desc, w_idx) {
                    RT_SFIELD_RAW64 | RT_SFIELD_BOOL | RT_SFIELD_F64 | RT_SFIELD_F32 => {}
                    _ => {
                        let start = w_idx * 8;
                        let word = u64::from_le_bytes(raw_bytes[start..start + 8].try_into().ok()?);
                        if !RuntimeValue::from_raw(word).is_inline_transfer_value() {
                            return None;
                        }
                    }
                }
            }
            Some(ChannelGraphNode::ValueStruct {
                nominal_type_id,
                layout_desc,
                raw_bytes,
                tagged_fields,
            })
        }
        15 => {
            let raw = reader.u64()?;
            let channel_id = reader.u64()?;
            Some(ChannelGraphNode::ChannelHandle { raw, channel_id })
        }
        _ => None,
    }
}

/// Encode an acyclic transferable value graph (lists, dicts, tuples, structs,
/// objects, enums, wide ints, units, etc.) into a verified transfer byte buffer
/// addressed to `target_domain`. Refuses closures, forged pointers, and cycles.
pub(crate) fn encode_actor_graph_bytes(
    value: RuntimeValue,
    source_domain: TransferDomain,
    target_domain: TransferDomain,
) -> Option<Vec<u8>> {
    let graph = RuntimeChannelGraph::from_value(value, source_domain, target_domain)?;
    let env_bytes = graph.envelope.encode()?;
    let mut payload = Vec::new();
    encode_graph_node_wire(&graph.root, &mut payload, 0)?;
    let checksum = actor_graph_checksum(&payload);
    let mut out = Vec::with_capacity(ACTOR_GRAPH_HEADER_LEN + payload.len());
    out.extend_from_slice(&env_bytes);
    out.extend_from_slice(&ACTOR_GRAPH_MAGIC);
    out.extend_from_slice(&checksum.to_le_bytes());
    out.extend_from_slice(&payload);
    Some(out)
}

/// Decode and materialize a value graph encoded by `encode_actor_graph_bytes`
/// for `target` domain, verifying the envelope, magic, checksum, and full
/// consumption of the payload.
pub(crate) fn decode_actor_graph_bytes(bytes: &[u8], target: TransferDomain) -> Option<RuntimeValue> {
    if bytes.len() < ACTOR_GRAPH_HEADER_LEN {
        return None;
    }
    let env_len = super::transfer::TRANSFER_ENVELOPE_LEN;
    let envelope = RuntimeTransferEnvelopeV1::decode(&bytes[..env_len])?;
    if envelope.target_domain() != target
        || envelope.mode != super::transfer::TransferMode::Copy
        || envelope.payload != super::transfer::TransferPayload::EncodedCopy
    {
        return None;
    }
    if bytes[env_len..env_len + 8] != ACTOR_GRAPH_MAGIC {
        return None;
    }
    let expected_checksum = u64::from_le_bytes(bytes[env_len + 8..ACTOR_GRAPH_HEADER_LEN].try_into().ok()?);
    let payload = &bytes[ACTOR_GRAPH_HEADER_LEN..];
    if actor_graph_checksum(payload) != expected_checksum {
        return None;
    }
    let mut reader = WireReader { data: payload, pos: 0 };
    let mut budget = ChannelGraphBudget::new();
    let root = decode_graph_node_wire(&mut reader, 0, &mut budget)?;
    if reader.pos != payload.len() {
        return None;
    }
    RuntimeChannelGraph { envelope, root }.materialize_for_target(target)
}

fn encode_graph_node(
    value: RuntimeValue,
    depth: usize,
    visiting: &mut HashSet<usize>,
    budget: &mut ChannelGraphBudget,
) -> Option<ChannelGraphNode> {
    if depth > MAX_CHANNEL_GRAPH_DEPTH || !budget.take_node() {
        return None;
    }
    if value.is_inline_transfer_value() {
        return Some(ChannelGraphNode::Inline(value.to_raw()));
    }
    let Some(heap_type) = registered_heap_type(value) else {
        return encode_value_struct_node(value, depth, visiting, budget);
    };
    match heap_type {
        HeapObjectType::Float => with_typed_ptr::<HeapFloat, _>(value, HeapObjectType::Float, |ptr| unsafe {
            ChannelGraphNode::Float((*ptr).value.to_bits())
        }),
        HeapObjectType::UInt => with_typed_ptr::<HeapUInt, _>(value, HeapObjectType::UInt, |ptr| unsafe {
            ChannelGraphNode::UInt((*ptr).value)
        }),
        HeapObjectType::Int => with_typed_ptr::<HeapInt, _>(value, HeapObjectType::Int, |ptr| unsafe {
            ChannelGraphNode::Int((*ptr).value)
        }),
        HeapObjectType::String => {
            let bytes = with_typed_ptr::<RuntimeString, _>(value, HeapObjectType::String, |ptr| unsafe {
                let len = (*ptr).len as usize;
                if len > budget.remaining_bytes {
                    return None;
                }
                Some((*ptr).as_bytes().to_vec())
            })??;
            if !budget.take_bytes(bytes.len()) {
                return None;
            }
            Some(ChannelGraphNode::String(bytes))
        }
        HeapObjectType::Channel => {
            let (_, channel_id) = channel_state(value)?;
            Some(ChannelGraphNode::ChannelHandle {
                raw: value.to_raw(),
                channel_id,
            })
        }
        HeapObjectType::Unit => {
            let addr = value.as_heap_ptr() as usize;
            if !visiting.insert(addr) {
                return None;
            }
            let result = (|| {
                let (type_id, inner) = with_typed_ptr::<HeapUnit, _>(value, HeapObjectType::Unit, |ptr| unsafe {
                    ((*ptr).unit_type_id, (*ptr).inner_tagged_val)
                })?;
                let encoded_inner = encode_graph_node(inner, depth + 1, visiting, budget)?;
                Some(ChannelGraphNode::Unit {
                    type_id,
                    inner: Box::new(encoded_inner),
                })
            })();
            visiting.remove(&addr);
            result
        }
        HeapObjectType::Array => {
            let addr = value.as_heap_ptr() as usize;
            if !visiting.insert(addr) {
                return None;
            }
            enum ArraySnapshot {
                Bytes(Vec<u8>),
                Words { words: Vec<u64>, flags: u8 },
                Tagged(Vec<RuntimeValue>),
            }
            let result = (|| {
                let snapshot = with_typed_ptr::<RuntimeArray, _>(value, HeapObjectType::Array, |ptr| unsafe {
                    let arr = &*ptr;
                    let len = arr.len as usize;
                    if arr.is_byte_packed() {
                        if len > budget.remaining_bytes {
                            return None;
                        }
                        let bytes = if arr.data.is_null() || len == 0 {
                            Vec::new()
                        } else {
                            std::slice::from_raw_parts(arr.data as *const u8, len).to_vec()
                        };
                        Some(ArraySnapshot::Bytes(bytes))
                    } else if arr.is_u64_packed() {
                        let byte_len = len.checked_mul(std::mem::size_of::<u64>())?;
                        if byte_len > budget.remaining_bytes {
                            return None;
                        }
                        let flags = arr.header.gc_flags & (gc_flags::LAZY_WORDS | gc_flags::F64_PACKED);
                        let words = if arr.data.is_null() || len == 0 {
                            Vec::new()
                        } else {
                            std::slice::from_raw_parts(arr.data as *const u64, len).to_vec()
                        };
                        Some(ArraySnapshot::Words { words, flags })
                    } else {
                        if len > budget.remaining_nodes {
                            return None;
                        }
                        Some(ArraySnapshot::Tagged(arr.as_slice().to_vec()))
                    }
                })??;
                match snapshot {
                    ArraySnapshot::Bytes(bytes) => {
                        if !budget.take_bytes(bytes.len()) {
                            return None;
                        }
                        Some(ChannelGraphNode::ByteArray(bytes))
                    }
                    ArraySnapshot::Words { words, flags } => {
                        let byte_len = words.len().checked_mul(std::mem::size_of::<u64>())?;
                        if !budget.take_bytes(byte_len) {
                            return None;
                        }
                        Some(ChannelGraphNode::WordArray { words, flags })
                    }
                    ArraySnapshot::Tagged(slots) => {
                        let mut encoded = Vec::with_capacity(slots.len());
                        for slot in slots {
                            encoded.push(encode_graph_node(slot, depth + 1, visiting, budget)?);
                        }
                        Some(ChannelGraphNode::Array(encoded))
                    }
                }
            })();
            visiting.remove(&addr);
            result
        }
        HeapObjectType::Tuple => {
            let addr = value.as_heap_ptr() as usize;
            if !visiting.insert(addr) {
                return None;
            }
            let result = (|| {
                let slots = with_typed_ptr::<RuntimeTuple, _>(value, HeapObjectType::Tuple, |ptr| unsafe {
                    let len = (*ptr).len as usize;
                    if len > budget.remaining_nodes {
                        return None;
                    }
                    Some((*ptr).as_slice().to_vec())
                })??;
                let mut encoded = Vec::with_capacity(slots.len());
                for slot in slots {
                    encoded.push(encode_graph_node(slot, depth + 1, visiting, budget)?);
                }
                Some(ChannelGraphNode::Tuple(encoded))
            })();
            visiting.remove(&addr);
            result
        }
        HeapObjectType::Dict => {
            let addr = value.as_heap_ptr() as usize;
            if !visiting.insert(addr) {
                return None;
            }
            let result = (|| {
                let entries = with_typed_ptr::<RuntimeDict, _>(value, HeapObjectType::Dict, |ptr| unsafe {
                    let len = (*ptr).len as usize;
                    if len.saturating_mul(2) > budget.remaining_nodes {
                        return None;
                    }
                    Some(dict_ordered_entries(ptr))
                })??;
                let mut encoded = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    let ek = encode_graph_node(k, depth + 1, visiting, budget)?;
                    let ev = encode_graph_node(v, depth + 1, visiting, budget)?;
                    encoded.push((ek, ev));
                }
                Some(ChannelGraphNode::Dict(encoded))
            })();
            visiting.remove(&addr);
            result
        }
        HeapObjectType::Object => {
            let addr = value.as_heap_ptr() as usize;
            if !visiting.insert(addr) {
                return None;
            }
            let result = (|| {
                let (class_id, fields) =
                    with_typed_ptr::<RuntimeObject, _>(value, HeapObjectType::Object, |ptr| unsafe {
                        let len = (*ptr).field_count as usize;
                        if len > budget.remaining_nodes {
                            return None;
                        }
                        Some(((*ptr).class_id, (*ptr).fields().to_vec()))
                    })??;
                let mut encoded = Vec::with_capacity(fields.len());
                for field in fields {
                    encoded.push(encode_graph_node(field, depth + 1, visiting, budget)?);
                }
                Some(ChannelGraphNode::Object {
                    class_id,
                    fields: encoded,
                })
            })();
            visiting.remove(&addr);
            result
        }
        HeapObjectType::Enum => {
            let addr = value.as_heap_ptr() as usize;
            if !visiting.insert(addr) {
                return None;
            }
            let result = (|| {
                let (enum_id, discriminant, payload, flags) =
                    with_typed_ptr::<RuntimeEnum, _>(value, HeapObjectType::Enum, |ptr| unsafe {
                        ((*ptr).enum_id, (*ptr).discriminant, (*ptr).payload, (*ptr).header.reserved)
                    })?;
                let semantic_flags = flags & WIRE_ENUM_FLAGS_MASK;
                let (out_flags, encoded_payload) =
                    if (semantic_flags & RT_ENUM_FLAG_RAW_F64_PAYLOAD) != 0
                        || enum_payload_is_raw_f64(enum_id, discriminant)
                    {
                        (
                            semantic_flags | RT_ENUM_FLAG_RAW_F64_PAYLOAD,
                            EncodedEnumPayload::RawF64(payload.to_raw()),
                        )
                    } else {
                        (
                            semantic_flags & !RT_ENUM_FLAG_RAW_F64_PAYLOAD,
                            EncodedEnumPayload::Value(Box::new(encode_graph_node(payload, depth + 1, visiting, budget)?)),
                        )
                    };
                Some(ChannelGraphNode::Enum {
                    enum_id,
                    discriminant,
                    flags: out_flags,
                    payload: encoded_payload,
                })
            })();
            visiting.remove(&addr);
            result
        }
        _ => None,
    }
}

fn encode_value_struct_node(
    value: RuntimeValue,
    depth: usize,
    visiting: &mut HashSet<usize>,
    budget: &mut ChannelGraphBudget,
) -> Option<ChannelGraphNode> {
    if let Some((base, nominal_type_id, layout)) = lookup_value_struct(value) {
        let (byte_size, layout_desc) = match lookup_raw_value_struct_info(value) {
            Some((_, bytes, desc)) => (bytes, desc),
            None => {
                let min_bytes = layout
                    .fields
                    .iter()
                    .map(|f| (f.byte_offset as usize).saturating_add(f.kind.access_width() as usize))
                    .max()
                    .unwrap_or(8);
                let aligned = (min_bytes.max(8) + 7) & !7;
                (aligned, 0)
            }
        };
        if byte_size == 0 || !budget.take_bytes(byte_size) || layout.fields.len() > budget.remaining_nodes {
            return None;
        }
        if !visiting.insert(base) {
            return None;
        }
        let result = (|| {
            let mut raw_bytes = unsafe { std::slice::from_raw_parts(base as *const u8, byte_size).to_vec() };
            let mut tagged_fields = Vec::new();
            for field in &layout.fields {
                let end = (field.byte_offset as usize).checked_add(field.kind.access_width() as usize)?;
                if end > byte_size {
                    return None;
                }
                match field.kind {
                    ValueStructFieldKind::Tagged | ValueStructFieldKind::OptionalTagged => {
                        let raw_word = unsafe { read_struct_u64(base, field.byte_offset) };
                        let encoded =
                            encode_graph_node(RuntimeValue::from_raw(raw_word), depth + 1, visiting, budget)?;
                        let off = field.byte_offset as usize;
                        if off.checked_add(8).is_some_and(|e| e <= raw_bytes.len()) {
                            raw_bytes[off..off + 8].fill(0);
                        }
                        tagged_fields.push((field.byte_offset, encoded));
                    }
                    ValueStructFieldKind::Char => {
                        let raw_word = unsafe { read_struct_u64(base, field.byte_offset) };
                        let rv = RuntimeValue::from_raw(raw_word);
                        if registered_heap_type(rv) == Some(HeapObjectType::String) {
                            let encoded = encode_graph_node(rv, depth + 1, visiting, budget)?;
                            let off = field.byte_offset as usize;
                            if off.checked_add(8).is_some_and(|e| e <= raw_bytes.len()) {
                                raw_bytes[off..off + 8].fill(0);
                            }
                            tagged_fields.push((field.byte_offset, encoded));
                        }
                    }
                    ValueStructFieldKind::I64
                    | ValueStructFieldKind::U64
                    | ValueStructFieldKind::F64
                    | ValueStructFieldKind::F32
                    | ValueStructFieldKind::Bool => {}
                }
            }
            Some(ChannelGraphNode::ValueStruct {
                nominal_type_id,
                layout_desc,
                raw_bytes,
                tagged_fields,
            })
        })();
        visiting.remove(&base);
        return result;
    }

    let (base, byte_size, layout_desc) = lookup_raw_value_struct_info(value)?;
    if byte_size == 0 || !budget.take_bytes(byte_size) {
        return None;
    }
    let words = byte_size / 8;
    if words > budget.remaining_nodes {
        return None;
    }
    if !visiting.insert(base) {
        return None;
    }
    let result = (|| {
        let mut raw_bytes = unsafe { std::slice::from_raw_parts(base as *const u8, byte_size).to_vec() };
        let start_word = if (layout_desc & RT_STRUCT_LAYOUT_HAS_VTABLE_BIT) != 0 && words > 0 {
            1
        } else {
            0
        };
        let mut tagged_fields = Vec::new();
        for w_idx in start_word..words {
            let off = (w_idx * 8) as u32;
            let word = unsafe { read_struct_u64(base, off) };
            match unpack_struct_layout_field_kind(layout_desc, w_idx - start_word) {
                RT_SFIELD_RAW64 | RT_SFIELD_BOOL | RT_SFIELD_F64 | RT_SFIELD_F32 => {}
                RT_SFIELD_TAGGED => {
                    let encoded = encode_graph_node(RuntimeValue::from_raw(word), depth + 1, visiting, budget)?;
                    raw_bytes[w_idx * 8..w_idx * 8 + 8].fill(0);
                    tagged_fields.push((off, encoded));
                }
                RT_SFIELD_AUTO | _ => {
                    let rv = RuntimeValue::from_raw(word);
                    if rv.tag() == super::tags::TAG_HEAP
                        && (registered_heap_type(rv).is_some()
                            || lookup_value_struct(rv).is_some()
                            || lookup_raw_value_struct_info(rv).is_some()
                            || rt_struct_type_id_of(rv) != 0)
                    {
                        let encoded = encode_graph_node(rv, depth + 1, visiting, budget)?;
                        raw_bytes[w_idx * 8..w_idx * 8 + 8].fill(0);
                        tagged_fields.push((off, encoded));
                    }
                }
            }
        }
        Some(ChannelGraphNode::ValueStruct {
            nominal_type_id: rt_struct_type_id_of(value),
            layout_desc,
            raw_bytes,
            tagged_fields,
        })
    })();
    visiting.remove(&base);
    result
}

fn materialize_graph_node(node: &ChannelGraphNode, rollback: &mut MaterializedRollback) -> Option<RuntimeValue> {
    match node {
        ChannelGraphNode::Inline(bits) => {
            let rv = RuntimeValue::from_raw(*bits);
            rv.is_inline_transfer_value().then_some(rv)
        }
        ChannelGraphNode::Float(bits) => {
            let rv = RuntimeValue::from_float(f64::from_bits(*bits));
            if rv.is_heap() {
                rollback.heap_values.push(rv);
            }
            Some(rv)
        }
        ChannelGraphNode::UInt(v) => {
            let rv = RuntimeValue::from_u64(*v);
            if !rv.is_heap() {
                return None;
            }
            rollback.heap_values.push(rv);
            Some(rv)
        }
        ChannelGraphNode::Int(v) => {
            let rv = RuntimeValue::from_int(*v);
            if rv.is_heap() {
                rollback.heap_values.push(rv);
            }
            Some(rv)
        }
        ChannelGraphNode::String(bytes) => {
            let rv = rt_string_new(bytes.as_ptr(), bytes.len() as u64);
            if !rv.is_heap() {
                return None;
            }
            rollback.heap_values.push(rv);
            Some(rv)
        }
        ChannelGraphNode::Unit { type_id, inner } => {
            let inner_val = materialize_graph_node(inner, rollback)?;
            let rv = RuntimeValue::from_unit(*type_id, inner_val);
            if !rv.is_heap() {
                return None;
            }
            rollback.heap_values.push(rv);
            Some(rv)
        }
        ChannelGraphNode::ByteArray(bytes) => {
            let rv = array_new_from_packed_bytes(bytes);
            if !rv.is_heap() {
                return None;
            }
            rollback.heap_values.push(rv);
            Some(rv)
        }
        ChannelGraphNode::WordArray { words, flags } => {
            let rv = array_new_from_packed_u64(words, *flags);
            if !rv.is_heap() {
                return None;
            }
            rollback.heap_values.push(rv);
            Some(rv)
        }
        ChannelGraphNode::Array(elems) => {
            let arr = rt_array_new(elems.len() as u64);
            if !arr.is_heap() {
                return None;
            }
            rollback.heap_values.push(arr);
            for elem_node in elems {
                let elem = materialize_graph_node(elem_node, rollback)?;
                if !rt_array_push(arr, elem) {
                    return None;
                }
            }
            Some(arr)
        }
        ChannelGraphNode::Tuple(elems) => {
            if elems.is_empty() {
                return Some(rt_tuple_new(0));
            }
            let tup = rt_tuple_new(elems.len() as u64);
            if !tup.is_heap() {
                return None;
            }
            rollback.heap_values.push(tup);
            for (idx, elem_node) in elems.iter().enumerate() {
                let elem = materialize_graph_node(elem_node, rollback)?;
                if !rt_tuple_set(tup, idx as u64, elem) {
                    return None;
                }
            }
            Some(tup)
        }
        ChannelGraphNode::Dict(entries) => {
            let dict = rt_dict_new(entries.len().max(8) as u64);
            if !dict.is_heap() {
                return None;
            }
            rollback.heap_values.push(dict);
            for (k_node, v_node) in entries {
                let k = materialize_graph_node(k_node, rollback)?;
                let v = materialize_graph_node(v_node, rollback)?;
                if !rt_dict_set(dict, k, v) {
                    return None;
                }
            }
            Some(dict)
        }
        ChannelGraphNode::Object { class_id, fields } => {
            let obj = rt_object_new(*class_id, fields.len() as u32);
            if !obj.is_heap() {
                return None;
            }
            rollback.heap_values.push(obj);
            for (idx, f_node) in fields.iter().enumerate() {
                let f = materialize_graph_node(f_node, rollback)?;
                if !rt_object_field_set(obj, idx as u32, f) {
                    return None;
                }
            }
            Some(obj)
        }
        ChannelGraphNode::Enum {
            enum_id,
            discriminant,
            flags,
            payload,
        } => {
            let materialized_payload = match payload {
                EncodedEnumPayload::RawF64(bits) => RuntimeValue::from_raw(*bits),
                EncodedEnumPayload::Value(inner) => materialize_graph_node(inner, rollback)?,
            };
            let e = enum_new_with_flags(*enum_id, *discriminant, materialized_payload, *flags);
            if !e.is_heap() {
                return None;
            }
            rollback.heap_values.push(e);
            Some(e)
        }
        ChannelGraphNode::ValueStruct {
            nominal_type_id,
            layout_desc,
            raw_bytes,
            tagged_fields,
        } => {
            if raw_bytes.len() < 8 || raw_bytes.len() % 8 != 0 {
                return None;
            }
            // Materialize every child field before allocating the struct block
            // and track the allocated raw block in rollback so any failure in a
            // sibling/enclosing node releases it cleanly without leaking.
            let mut materialized_fields = Vec::with_capacity(tagged_fields.len());
            for (offset, field_node) in tagged_fields {
                let off_usize = *offset as usize;
                if *offset % 8 != 0 || off_usize.checked_add(8).is_none_or(|end| end > raw_bytes.len()) {
                    return None;
                }
                let fv = materialize_graph_node(field_node, rollback)?;
                materialized_fields.push((*offset, fv));
            }
            let ptr = unsafe { alloc_value_struct_raw(raw_bytes.len(), *layout_desc, *nominal_type_id) };
            if ptr.is_null() {
                return None;
            }
            rollback.struct_ptrs.push(ptr);
            unsafe {
                if !raw_bytes.is_empty() {
                    std::ptr::copy_nonoverlapping(raw_bytes.as_ptr(), ptr, raw_bytes.len());
                }
                let base = ptr as usize;
                for (offset, fv) in materialized_fields {
                    write_struct_u64(base, offset, fv.to_raw());
                }
            }
            Some(RuntimeValue::from_raw((ptr as u64) | super::tags::TAG_HEAP))
        }
        ChannelGraphNode::ChannelHandle { raw, channel_id } => {
            let rv = RuntimeValue::from_raw(*raw);
            let (_, actual_id) = channel_state(rv)?;
            (actual_id == *channel_id).then_some(rv)
        }
    }
}

/// One admitted channel message.
///
/// Inline scalars travel as a 48-byte inline packet; single heap leaves (text,
/// boxed numeric scalars) travel as a schema-checked encoded copy; acyclic
/// containers and composite values (lists, dicts, tuples, structs/objects,
/// enums/Options/Results, wide ints, units) travel as a deep-isolated pure-Rust
/// graph snapshot materialized cleanly on the receiver side. Refused or cyclic
/// values never enter the queue — send fails closed with status 3.
enum RuntimeChannelPacket {
    Inline(RuntimeTransferPacket),
    Encoded(RuntimeEncodedCopy),
    Graph(RuntimeChannelGraph),
}

impl RuntimeChannelPacket {
    /// Decode this packet for a receiver in `target` domain.
    fn into_runtime_value_for_target(self, target: TransferDomain) -> Option<RuntimeValue> {
        match self {
            RuntimeChannelPacket::Inline(packet) => packet.runtime_value_for_target(target),
            RuntimeChannelPacket::Encoded(copy) => copy.materialize_for_target(target),
            RuntimeChannelPacket::Graph(graph) => graph.materialize_for_target(target),
        }
    }
}

/// Admit one value into a channel packet: inline scalars first, then
/// encoded heap leaves, then deep-isolated acyclic value graphs. Returns
/// `None` for non-transferable values (closures, cyclic graphs, unknown heap
/// identity, depth/budget overflow), so the send fails closed with status 3.
fn channel_packet_for_value(value: RuntimeValue) -> Option<RuntimeChannelPacket> {
    RuntimeTransferPacket::inline_copy(value, TransferDomain::Parent, TransferDomain::Thread)
        .map(RuntimeChannelPacket::Inline)
        .or_else(|| {
            RuntimeEncodedCopy::from_value(value, TransferDomain::Parent, TransferDomain::Thread)
                .map(RuntimeChannelPacket::Encoded)
        })
        .or_else(|| {
            RuntimeChannelGraph::from_value(value, TransferDomain::Parent, TransferDomain::Thread)
                .map(RuntimeChannelPacket::Graph)
        })
}

struct RuntimeChannelState {
    sender: Mutex<Option<SyncSender<RuntimeChannelPacket>>>,
    receiver: Mutex<Receiver<RuntimeChannelPacket>>,
    closed: AtomicBool,
}

/// A channel pair (sender + receiver bundled together).
///
/// The heap object owns one boxed `Arc`; operations clone that `Arc` while the
/// heap-allocation registry is locked. A concurrent free can therefore remove
/// the handle without invalidating an operation that already acquired state.
#[repr(C)]
pub struct RuntimeChannel {
    pub header: HeapHeader,
    state: *mut Arc<RuntimeChannelState>,
    /// Channel ID
    pub channel_id: u64,
}

// Track channel IDs
static NEXT_CHANNEL_ID: AtomicU64 = AtomicU64::new(1);

// ============================================================================
// Channel SFFI Functions
// ============================================================================

fn channel_new_with_capacity(capacity: usize) -> RuntimeValue {
    let (tx, rx) = mpsc::sync_channel::<RuntimeChannelPacket>(capacity);
    let channel_id = NEXT_CHANNEL_ID.fetch_add(1, Ordering::SeqCst);

    let state = Box::into_raw(Box::new(Arc::new(RuntimeChannelState {
        sender: Mutex::new(Some(tx)),
        receiver: Mutex::new(rx),
        closed: AtomicBool::new(false),
    })));

    let size = std::mem::size_of::<RuntimeChannel>();
    let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();

    unsafe {
        let ptr = crate::oom::alloc_zeroed("channel", layout) as *mut RuntimeChannel;

        (*ptr).header = HeapHeader::new(HeapObjectType::Channel, size as u32);
        (*ptr).state = state;
        (*ptr).channel_id = channel_id;

        register_heap_ptr(ptr as *mut HeapHeader);
        RuntimeValue::from_heap_ptr(ptr as *mut HeapHeader)
    }
}

/// Create a new channel with default capacity. Returns a channel pair with sender and receiver.
#[no_mangle]
pub extern "C" fn rt_channel_new() -> RuntimeValue {
    channel_new_with_capacity(DEFAULT_CHANNEL_CAPACITY)
}

/// Create a new bounded channel with explicit finite capacity (`1..=1_073_741_824`).
/// Returns `RuntimeValue::NIL` when capacity is non-positive or exceeds the maximum bound.
#[no_mangle]
pub extern "C" fn rt_channel_new_bounded(capacity: i64) -> RuntimeValue {
    if capacity <= 0 || capacity > MAX_BOUNDED_CHANNEL_CAPACITY {
        return RuntimeValue::NIL;
    }
    channel_new_with_capacity(capacity as usize)
}

fn channel_state(value: RuntimeValue) -> Option<(Arc<RuntimeChannelState>, u64)> {
    with_typed_ptr::<RuntimeChannel, _>(value, HeapObjectType::Channel, |ptr| unsafe {
        let state = (*ptr).state;
        (!state.is_null()).then(|| ((&*state).clone(), (*ptr).channel_id))
    })?
}

/// Send a value through the channel with explicit checked status:
/// - `1` (`CHANNEL_SEND_ACCEPTED`): value was queued
/// - `2` (`CHANNEL_SEND_FULL`): open bounded channel is currently at capacity
/// - `0` (`CHANNEL_SEND_CLOSED`): closed, disconnected, or invalid channel handle
/// - `3` (`CHANNEL_SEND_UNSUPPORTED_TRANSFER`): non-transferable value refused before enqueue
#[no_mangle]
#[inline(never)] // a mixed link redirects this symbol to the C owner
pub extern "C" fn rt_channel_send_checked(channel: RuntimeValue, value: RuntimeValue) -> i64 {
    let Some((state, _)) = channel_state(channel) else {
        return CHANNEL_SEND_CLOSED;
    };
    if state.closed.load(Ordering::Acquire) {
        return CHANNEL_SEND_CLOSED;
    }
    // The legacy channel API has no endpoint-role metadata. Until typed channel
    // endpoints land, its admitted compatibility route is parent -> thread.
    // Text and boxed numeric leaves travel as an encoded copy; every other
    // non-transferable value is refused (status 3) rather than silently
    // dropped, so callers can distinguish transfer refusal from closure or full.
    let Some(packet) = channel_packet_for_value(value) else {
        return CHANNEL_SEND_UNSUPPORTED_TRANSFER;
    };

    let result = match state.sender.lock() {
        Ok(guard) => {
            if state.closed.load(Ordering::Acquire) {
                CHANNEL_SEND_CLOSED
            } else {
                match guard.as_ref() {
                    Some(sender) => match sender.try_send(packet) {
                        Ok(()) => CHANNEL_SEND_ACCEPTED,
                        Err(TrySendError::Full(_)) => CHANNEL_SEND_FULL,
                        Err(TrySendError::Disconnected(_)) => CHANNEL_SEND_CLOSED,
                    },
                    None => CHANNEL_SEND_CLOSED,
                }
            }
        }
        Err(_) => CHANNEL_SEND_CLOSED,
    };
    result
}

/// Send a value through the channel.
/// Returns 1 on success, 0 when full, closed, disconnected, or non-transferable.
#[no_mangle]
pub extern "C" fn rt_channel_send(channel: RuntimeValue, value: RuntimeValue) -> i64 {
    if rt_channel_send_checked(channel, value) == CHANNEL_SEND_ACCEPTED {
        1
    } else {
        0
    }
}

fn channel_pop_checked(channel: RuntimeValue, out: *mut i64, blocking: bool) -> i64 {
    if out.is_null() {
        return CHANNEL_RECV_CLOSED;
    }
    let Some((state, _)) = channel_state(channel) else {
        return CHANNEL_RECV_CLOSED;
    };

    let Ok(guard) = state.receiver.lock() else {
        return CHANNEL_RECV_CLOSED;
    };

    // Always try nonblocking dequeue first so buffered messages still drain in
    // FIFO order after `rt_channel_close` while leaving `*out` untouched on
    // non-present statuses. When `closed` becomes visible after an initial
    // `Empty`, re-check `try_recv()` once because `rt_channel_close` drops
    // `sender` BEFORE setting `closed` with Release semantics.
    let packet = match guard.try_recv() {
        Ok(packet) => Some(packet),
        Err(TryRecvError::Disconnected) => return CHANNEL_RECV_CLOSED,
        Err(TryRecvError::Empty) => {
            if state.closed.load(Ordering::Acquire) {
                match guard.try_recv() {
                    Ok(packet) => Some(packet),
                    Err(_) => return CHANNEL_RECV_CLOSED,
                }
            } else if !blocking {
                return CHANNEL_RECV_EMPTY;
            } else {
                match guard.recv_timeout(Duration::from_secs(30)) {
                    Ok(packet) => Some(packet),
                    Err(_) => return CHANNEL_RECV_CLOSED,
                }
            }
        }
    };

    let Some(packet) = packet else {
        return CHANNEL_RECV_CLOSED;
    };
    match packet.into_runtime_value_for_target(TransferDomain::Thread) {
        Some(rv) => {
            unsafe {
                *out = rv.to_raw() as i64;
            }
            CHANNEL_RECV_PRESENT
        }
        None => CHANNEL_RECV_CLOSED,
    }
}

/// Receive a value from the channel (blocking with timeout) with explicit checked status:
/// - `1` (`CHANNEL_RECV_PRESENT`): value decoded and stored in `*out`
/// - `0` (`CHANNEL_RECV_CLOSED`): closed, disconnected, timed out, invalid handle, or null `out`
#[no_mangle]
pub extern "C" fn rt_channel_recv_checked(channel: RuntimeValue, out: *mut i64) -> i64 {
    channel_pop_checked(channel, out, true)
}

/// Try to receive a value from the channel without blocking, with explicit checked status:
/// - `1` (`CHANNEL_RECV_PRESENT`): value decoded and stored in `*out`
/// - `2` (`CHANNEL_RECV_EMPTY`): open channel currently has no queued items (`*out` untouched)
/// - `0` (`CHANNEL_RECV_CLOSED`): closed, disconnected, invalid handle, or null `out`
#[no_mangle]
pub extern "C" fn rt_channel_try_recv_checked(channel: RuntimeValue, out: *mut i64) -> i64 {
    channel_pop_checked(channel, out, false)
}

/// Receive a value from the channel (blocking with timeout).
/// Buffered messages remain receivable in FIFO order after `rt_channel_close`.
/// Returns the received value, or NIL if the channel is closed and empty or after timeout.
#[no_mangle]
pub extern "C" fn rt_channel_recv(channel: RuntimeValue) -> RuntimeValue {
    let Some((state, _)) = channel_state(channel) else {
        return RuntimeValue::NIL;
    };

    let Ok(guard) = state.receiver.lock() else {
        return RuntimeValue::NIL;
    };
    let packet = match guard.try_recv() {
        Ok(packet) => Some(packet),
        Err(TryRecvError::Disconnected) => None,
        Err(TryRecvError::Empty) => {
            if state.closed.load(Ordering::Acquire) {
                guard.try_recv().ok()
            } else {
                guard.recv_timeout(Duration::from_secs(30)).ok()
            }
        }
    };
    packet
        .and_then(|p| p.into_runtime_value_for_target(TransferDomain::Thread))
        .unwrap_or(RuntimeValue::NIL)
}

/// Try to receive a value from the channel without blocking.
/// Buffered messages remain receivable in FIFO order after `rt_channel_close`.
/// Returns the received value, or NIL if no value is available.
#[no_mangle]
pub extern "C" fn rt_channel_try_recv(channel: RuntimeValue) -> RuntimeValue {
    let Some((state, _)) = channel_state(channel) else {
        return RuntimeValue::NIL;
    };

    let Ok(guard) = state.receiver.lock() else {
        return RuntimeValue::NIL;
    };
    match guard.try_recv() {
        Ok(packet) => packet
            .into_runtime_value_for_target(TransferDomain::Thread)
            .unwrap_or(RuntimeValue::NIL),
        Err(TryRecvError::Empty) | Err(TryRecvError::Disconnected) => RuntimeValue::NIL,
    }
}

/// Receive a value with a timeout in milliseconds.
/// Buffered messages remain receivable in FIFO order after `rt_channel_close`.
/// Returns the received value, or NIL if timeout expires or closed and empty.
#[no_mangle]
pub extern "C" fn rt_channel_recv_timeout(channel: RuntimeValue, timeout_ms: i64) -> RuntimeValue {
    let Some((state, _)) = channel_state(channel) else {
        return RuntimeValue::NIL;
    };

    let timeout = if timeout_ms <= 0 {
        Duration::from_millis(1)
    } else {
        Duration::from_millis(timeout_ms as u64)
    };

    let Ok(guard) = state.receiver.lock() else {
        return RuntimeValue::NIL;
    };
    let packet = match guard.try_recv() {
        Ok(packet) => Some(packet),
        Err(TryRecvError::Disconnected) => None,
        Err(TryRecvError::Empty) => {
            if state.closed.load(Ordering::Acquire) {
                guard.try_recv().ok()
            } else {
                guard.recv_timeout(timeout).ok()
            }
        }
    };
    packet
        .and_then(|p| p.into_runtime_value_for_target(TransferDomain::Thread))
        .unwrap_or(RuntimeValue::NIL)
}

/// Close the channel. No more values can be sent after closing.
#[no_mangle]
pub extern "C" fn rt_channel_close(channel: RuntimeValue) {
    let Some((state, _)) = channel_state(channel) else {
        return;
    };
    // Drop `sender` BEFORE publishing `closed = true` under the sender lock so
    // every admitted send happens-before `closed.store(true, Release)` and
    // concurrent receivers can never observe `closed == true` ahead of an
    // admitted message.
    if let Ok(mut sender) = state.sender.lock() {
        sender.take();
        state.closed.store(true, Ordering::Release);
    } else {
        state.closed.store(true, Ordering::Release);
    };
}

/// Check if the channel is closed.
/// Returns 1 if closed, 0 if open.
#[no_mangle]
pub extern "C" fn rt_channel_is_closed(channel: RuntimeValue) -> i64 {
    let Some((state, _)) = channel_state(channel) else {
        return 1;
    };
    i64::from(state.closed.load(Ordering::Acquire))
}

/// Get the channel ID.
#[no_mangle]
pub extern "C" fn rt_channel_id(channel: RuntimeValue) -> i64 {
    let Some((_, channel_id)) = channel_state(channel) else {
        return 0;
    };
    channel_id as i64
}

/// Free a channel and its resources.
#[no_mangle]
pub extern "C" fn rt_channel_free(channel: RuntimeValue) {
    if !channel.is_heap() {
        return;
    }
    let ch_ptr = channel.as_heap_ptr() as *mut RuntimeChannel;
    if !unregister_heap_ptr_checked(ch_ptr as *mut HeapHeader) {
        return;
    }

    unsafe {
        if !(*ch_ptr).state.is_null() {
            drop(Box::from_raw((*ch_ptr).state));
        }

        let size = std::mem::size_of::<RuntimeChannel>();
        let layout = std::alloc::Layout::from_size_align(size, 8).unwrap();
        std::alloc::dealloc(ch_ptr as *mut u8, layout);
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::heap::{with_typed_ptr, HeapObjectType};
    use crate::value::{rt_array_free, rt_array_new, rt_string_new};
    use std::sync::Barrier;
    use std::thread;

    #[test]
    fn test_channel_new() {
        let ch = rt_channel_new();
        assert!(ch.is_heap());
        assert_eq!(rt_channel_is_closed(ch), 0);
        assert!(rt_channel_id(ch) > 0);
        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_send_recv() {
        let ch = rt_channel_new();

        // Send a value
        let val = RuntimeValue::from_int(42);
        let result = rt_channel_send(ch, val);
        assert_eq!(result, 1);

        // Receive the value
        let received = rt_channel_try_recv(ch);
        assert!(received.is_int());
        assert_eq!(received.as_int(), 42);

        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_try_recv_empty() {
        let ch = rt_channel_new();

        // Try to receive from empty channel
        let received = rt_channel_try_recv(ch);
        assert!(received.is_nil());

        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_close() {
        let ch = rt_channel_new();

        // Close the channel
        rt_channel_close(ch);
        assert_eq!(rt_channel_is_closed(ch), 1);

        // Send should fail after close
        let val = RuntimeValue::from_int(42);
        let result = rt_channel_send(ch, val);
        assert_eq!(result, 0);

        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_multiple_values() {
        let ch = rt_channel_new();

        // Send multiple values
        for i in 0..5 {
            let val = RuntimeValue::from_int(i);
            assert_eq!(rt_channel_send(ch, val), 1);
        }

        // Receive all values in order
        for i in 0..5 {
            let received = rt_channel_try_recv(ch);
            assert!(received.is_int());
            assert_eq!(received.as_int(), i);
        }

        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_rejects_forged_heap_value() {
        let forged_heap = RuntimeValue::from_raw(0x1001);

        assert_eq!(rt_channel_send(forged_heap, RuntimeValue::from_int(1)), 0);
        assert_eq!(rt_channel_recv(forged_heap), RuntimeValue::NIL);
        assert_eq!(rt_channel_try_recv(forged_heap), RuntimeValue::NIL);
        assert_eq!(rt_channel_recv_timeout(forged_heap, 1), RuntimeValue::NIL);
        assert_eq!(rt_channel_is_closed(forged_heap), 1);
        assert_eq!(rt_channel_id(forged_heap), 0);
        rt_channel_close(forged_heap);
        rt_channel_free(forged_heap);
    }

    #[test]
    fn test_channel_rejects_heap_tagged_payload() {
        let ch = rt_channel_new();
        let process_local_pointer = RuntimeValue::from_raw(0x1001);

        assert!(!process_local_pointer.is_inline_transfer_value());
        assert_eq!(rt_channel_send(ch, process_local_pointer), 0);
        assert_eq!(rt_channel_send(ch, RuntimeValue::from_raw(0x1004)), 0);
        assert_eq!(rt_channel_try_recv(ch), RuntimeValue::NIL);

        rt_channel_free(ch);
    }

    #[test]
    fn test_deep_copy_fails_closed_for_mutable_heap_graph() {
        let array = rt_array_new(1);
        assert!(array.is_heap());
        assert_eq!(array.deep_copy(), RuntimeValue::NIL);
        rt_array_free(array);
    }

    #[test]
    fn test_channel_has_finite_default_capacity() {
        let ch = rt_channel_new();
        for i in 0..DEFAULT_CHANNEL_CAPACITY {
            assert_eq!(rt_channel_send(ch, RuntimeValue::from_int(i as i64)), 1);
        }
        assert_eq!(rt_channel_send(ch, RuntimeValue::from_int(999)), 0);

        rt_channel_free(ch);
    }

    #[test]
    fn acquired_channel_state_outlives_handle_free() {
        let ch = rt_channel_new();
        let (state, channel_id) = channel_state(ch).unwrap();

        rt_channel_free(ch);
        assert_eq!(rt_channel_id(ch), 0);
        assert!(channel_id > 0);

        let packet = RuntimeTransferPacket::inline_copy(
            RuntimeValue::from_int(42),
            TransferDomain::Parent,
            TransferDomain::Thread,
        )
        .unwrap();
        state.sender.lock().unwrap().as_ref().unwrap().try_send(RuntimeChannelPacket::Inline(packet)).unwrap();
        let received = state.receiver.lock().unwrap().try_recv().unwrap();
        assert_eq!(
            received
                .into_runtime_value_for_target(TransferDomain::Thread)
                .unwrap()
                .as_int(),
            42
        );
    }

    #[test]
    fn test_channel_send_recv_text_same_thread() {
        let ch = rt_channel_new();
        let text = rt_string_new(b"hello-channel-text".as_ptr(), 18);
        assert_eq!(rt_channel_send(ch, text), 1);

        let received = rt_channel_try_recv(ch);
        assert!(received.is_heap());
        let round_tripped = with_typed_ptr::<crate::value::collections::RuntimeString, _>(
            received,
            HeapObjectType::String,
            |ptr| unsafe { (*ptr).as_bytes().to_vec() },
        )
        .expect("received value is a string");
        assert_eq!(round_tripped, b"hello-channel-text");

        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_cross_thread_text_and_i64() {
        let ch = rt_channel_new();

        let worker = thread::spawn(move || {
            // Literal-shaped sends from the child: text via the encoded-copy
            // route, i64 via the inline route.
            assert_eq!(rt_channel_send(ch, RuntimeValue::from_int(77)), 1);
            let text = rt_string_new(b"child-text".as_ptr(), 10);
            assert_eq!(rt_channel_send(ch, text), 1);
        });

        let first = rt_channel_recv_timeout(ch, 5_000);
        assert!(first.is_int());
        assert_eq!(first.as_int(), 77);

        let second = rt_channel_recv_timeout(ch, 5_000);
        assert!(second.is_heap());
        let bytes = with_typed_ptr::<crate::value::collections::RuntimeString, _>(
            second,
            HeapObjectType::String,
            |ptr| unsafe { (*ptr).as_bytes().to_vec() },
        )
        .expect("received value is a string");
        assert_eq!(bytes, b"child-text");

        worker.join().unwrap();
        rt_channel_free(ch);
    }

    #[test]
    fn concurrent_send_close_and_free_fail_closed() {
        let ch = rt_channel_new();
        let raw = ch.to_raw();
        let start = Arc::new(Barrier::new(3));

        let send_start = start.clone();
        let sender = thread::spawn(move || {
            let channel = RuntimeValue::from_raw(raw);
            send_start.wait();
            for value in 0..1_000 {
                let _ = rt_channel_send(channel, RuntimeValue::from_int(value));
            }
        });

        let close_start = start.clone();
        let closer = thread::spawn(move || {
            let channel = RuntimeValue::from_raw(raw);
            close_start.wait();
            rt_channel_close(channel);
        });

        start.wait();
        rt_channel_free(ch);
        sender.join().unwrap();
        closer.join().unwrap();

        assert_eq!(rt_channel_send(ch, RuntimeValue::from_int(1)), 0);
        assert_eq!(rt_channel_is_closed(ch), 1);
        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_new_bounded_rejects_invalid_capacity() {
        let zero = rt_channel_new_bounded(0);
        assert!(zero.is_nil());
        assert_eq!(rt_channel_send_checked(zero, RuntimeValue::from_int(1)), 0);

        let negative = rt_channel_new_bounded(-8);
        assert!(negative.is_nil());
        assert_eq!(rt_channel_send_checked(negative, RuntimeValue::from_int(1)), 0);

        let too_large = rt_channel_new_bounded(MAX_BOUNDED_CHANNEL_CAPACITY + 1);
        assert!(too_large.is_nil());
    }

    #[test]
    fn test_channel_send_checked_distinguishes_accepted_full_closed_and_unsupported() {
        let ch = rt_channel_new_bounded(2);
        assert!(ch.is_heap());
        assert_eq!(rt_channel_is_closed(ch), 0);

        // Accepted (1), including real zero payload
        assert_eq!(rt_channel_send_checked(ch, RuntimeValue::from_int(0)), 1);
        assert_eq!(rt_channel_send_checked(ch, RuntimeValue::from_int(10)), 1);

        // Full (2) when open channel reaches bounded capacity
        assert_eq!(rt_channel_send_checked(ch, RuntimeValue::from_int(20)), 2);
        // Legacy send still returns 0 when full
        assert_eq!(rt_channel_send(ch, RuntimeValue::from_int(20)), 0);
        assert_eq!(rt_channel_is_closed(ch), 0);

        // UnsupportedTransfer (3) for non-transferable payloads while open
        let forged_payload = RuntimeValue::from_raw(0x1001);
        assert_eq!(rt_channel_send_checked(ch, forged_payload), 3);
        let closure_payload = crate::value::objects::rt_closure_new(std::ptr::null(), 0);
        assert_eq!(rt_channel_send_checked(ch, closure_payload), 3);
        assert_eq!(rt_channel_send(ch, closure_payload), 0);
        free_transient_heap(closure_payload);
        let cyclic_array = rt_array_new(1);
        assert!(rt_array_push(cyclic_array, cyclic_array));
        assert_eq!(rt_channel_send_checked(ch, cyclic_array), 3);
        assert_eq!(rt_channel_send(ch, cyclic_array), 0);
        rt_array_free(cyclic_array);

        // Drain one item, then retry previously full payload -> Accepted (1)
        let first = rt_channel_try_recv(ch);
        assert!(first.is_int());
        assert_eq!(first.as_int(), 0);

        assert_eq!(rt_channel_send_checked(ch, RuntimeValue::from_int(20)), 1);
        // Full again at capacity 2
        assert_eq!(rt_channel_send_checked(ch, RuntimeValue::from_int(30)), 2);

        // Drain remaining items in strict FIFO order
        let second = rt_channel_try_recv(ch);
        assert!(second.is_int());
        assert_eq!(second.as_int(), 10);
        let third = rt_channel_try_recv(ch);
        assert!(third.is_int());
        assert_eq!(third.as_int(), 20);
        assert!(rt_channel_try_recv(ch).is_nil());

        // Close channel -> Closed (0)
        rt_channel_close(ch);
        assert_eq!(rt_channel_is_closed(ch), 1);
        assert_eq!(rt_channel_send_checked(ch, RuntimeValue::from_int(40)), 0);
        assert_eq!(rt_channel_send(ch, RuntimeValue::from_int(40)), 0);

        // Invalid / forged handle -> Closed (0)
        assert_eq!(
            rt_channel_send_checked(RuntimeValue::from_raw(0x1001), RuntimeValue::from_int(1)),
            0
        );

        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_recv_checked_distinguishes_present_empty_closed_and_null_out() {
        let ch = rt_channel_new_bounded(4);
        let mut out: i64 = 12345;

        // Open empty nonblocking -> Empty (2) without touching `*out`
        assert_eq!(rt_channel_try_recv_checked(ch, &mut out), CHANNEL_RECV_EMPTY);
        assert_eq!(out, 12345);

        // Null out pointer -> Closed/invalid (0)
        assert_eq!(rt_channel_try_recv_checked(ch, std::ptr::null_mut()), CHANNEL_RECV_CLOSED);
        assert_eq!(rt_channel_recv_checked(ch, std::ptr::null_mut()), CHANNEL_RECV_CLOSED);

        // Invalid / forged handle -> Closed/invalid (0)
        assert_eq!(
            rt_channel_try_recv_checked(RuntimeValue::from_raw(0x1001), &mut out),
            CHANNEL_RECV_CLOSED
        );
        assert_eq!(out, 12345);

        // Queue scalar 0, negative integer, and text, then close before draining
        assert_eq!(rt_channel_send_checked(ch, RuntimeValue::from_int(0)), CHANNEL_SEND_ACCEPTED);
        assert_eq!(rt_channel_send_checked(ch, RuntimeValue::from_int(-17)), CHANNEL_SEND_ACCEPTED);
        let text = rt_string_new(b"checked-recv-text".as_ptr(), 17);
        assert_eq!(rt_channel_send_checked(ch, text), CHANNEL_SEND_ACCEPTED);
        rt_channel_close(ch);

        // FIFO drain works even after close
        assert_eq!(rt_channel_try_recv_checked(ch, &mut out), CHANNEL_RECV_PRESENT);
        let rv0 = RuntimeValue::from_raw(out as u64);
        assert!(rv0.is_int());
        assert_eq!(rv0.as_int(), 0);

        assert_eq!(rt_channel_recv_checked(ch, &mut out), CHANNEL_RECV_PRESENT);
        let rv1 = RuntimeValue::from_raw(out as u64);
        assert!(rv1.is_int());
        assert_eq!(rv1.as_int(), -17);

        assert_eq!(rt_channel_try_recv_checked(ch, &mut out), CHANNEL_RECV_PRESENT);
        let rv2 = RuntimeValue::from_raw(out as u64);
        assert!(rv2.is_heap());
        let bytes = with_typed_ptr::<crate::value::collections::RuntimeString, _>(
            rv2,
            HeapObjectType::String,
            |ptr| unsafe { (*ptr).as_bytes().to_vec() },
        )
        .expect("received string");
        assert_eq!(bytes, b"checked-recv-text");

        // Closed + drained -> Closed (0), `*out` unchanged
        let sentinel = out;
        assert_eq!(rt_channel_try_recv_checked(ch, &mut out), CHANNEL_RECV_CLOSED);
        assert_eq!(out, sentinel);
        assert_eq!(rt_channel_recv_checked(ch, &mut out), CHANNEL_RECV_CLOSED);
        assert_eq!(out, sentinel);

        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_send_recv_list_exact_repro_and_isolation() {
        use crate::value::collections::{rt_array_free_deep, rt_array_get, rt_array_len, rt_array_set};

        let ch = rt_channel_new();
        let list = rt_array_new(2);
        assert!(rt_array_push(list, RuntimeValue::from_int(1)));
        assert!(rt_array_push(list, RuntimeValue::from_int(2)));

        assert_eq!(rt_channel_send_checked(ch, list), CHANNEL_SEND_ACCEPTED);
        assert_eq!(rt_channel_send(ch, RuntimeValue::from_int(5)), 1);

        // Mutate sender's list immediately after send while keeping it live —
        // receiver must observe the exact snapshot [1, 2] with a distinct heap identity.
        assert!(rt_array_set(list, 0, RuntimeValue::from_int(999)));
        assert!(rt_array_push(list, RuntimeValue::from_int(777)));

        let first = rt_channel_try_recv(ch);
        assert!(first.is_heap());
        assert_ne!(first.to_raw(), list.to_raw());
        assert_eq!(rt_array_len(first), 2);
        assert_eq!(rt_array_get(first, 0).as_int(), 1);
        assert_eq!(rt_array_get(first, 1).as_int(), 2);

        // Mutating and freeing sender's list after recv must not affect received copy.
        assert!(rt_array_set(list, 1, RuntimeValue::from_int(-42)));
        rt_array_free(list);
        assert_eq!(rt_array_get(first, 0).as_int(), 1);
        assert_eq!(rt_array_get(first, 1).as_int(), 2);
        assert_eq!(rt_array_free_deep(first), 1);

        let second = rt_channel_try_recv(ch);
        assert!(second.is_int());
        assert_eq!(second.as_int(), 5);
        assert!(rt_channel_try_recv(ch).is_nil());

        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_nested_lists_empty_list_text_list_and_dag() {
        use crate::value::collections::{rt_array_free_deep, rt_array_get, rt_array_len, rt_array_set};

        let ch = rt_channel_new();

        // Empty list
        let empty = rt_array_new(0);
        assert_eq!(rt_channel_send(ch, empty), 1);
        rt_array_free(empty);
        let got_empty = rt_channel_try_recv(ch);
        assert_eq!(rt_array_len(got_empty), 0);
        assert_eq!(rt_array_free_deep(got_empty), 1);

        // Nested lists [[1, 2], [3, 4]] with mutation after send
        let inner1 = rt_array_new(2);
        assert!(rt_array_push(inner1, RuntimeValue::from_int(1)));
        assert!(rt_array_push(inner1, RuntimeValue::from_int(2)));
        let inner2 = rt_array_new(2);
        assert!(rt_array_push(inner2, RuntimeValue::from_int(3)));
        assert!(rt_array_push(inner2, RuntimeValue::from_int(4)));
        let nested = rt_array_new(2);
        assert!(rt_array_push(nested, inner1));
        assert!(rt_array_push(nested, inner2));

        assert_eq!(rt_channel_send(ch, nested), 1);
        assert!(rt_array_set(inner1, 0, RuntimeValue::from_int(-99)));
        assert_eq!(rt_array_free_deep(nested), 1);

        let got_nested = rt_channel_try_recv(ch);
        assert_eq!(rt_array_len(got_nested), 2);
        let g0 = rt_array_get(got_nested, 0);
        let g1 = rt_array_get(got_nested, 1);
        assert_eq!(rt_array_get(g0, 0).as_int(), 1);
        assert_eq!(rt_array_get(g0, 1).as_int(), 2);
        assert_eq!(rt_array_get(g1, 0).as_int(), 3);
        assert_eq!(rt_array_get(g1, 1).as_int(), 4);
        assert_eq!(rt_array_free_deep(got_nested), 1);

        // List of strings ["a", "b"] (short cached) and ["alpha-channel", "beta-channel"] (heap-owned)
        let texts = rt_array_new(2);
        assert!(rt_array_push(texts, rt_string_new(b"a".as_ptr(), 1)));
        assert!(rt_array_push(texts, rt_string_new(b"b".as_ptr(), 1)));
        assert_eq!(rt_channel_send(ch, texts), 1);
        rt_array_free(texts);

        let got_texts = rt_channel_try_recv(ch);
        assert_eq!(rt_array_len(got_texts), 2);
        let s0 = with_typed_ptr::<RuntimeString, _>(rt_array_get(got_texts, 0), HeapObjectType::String, |p| unsafe {
            (*p).as_bytes().to_vec()
        })
        .unwrap();
        let s1 = with_typed_ptr::<RuntimeString, _>(rt_array_get(got_texts, 1), HeapObjectType::String, |p| unsafe {
            (*p).as_bytes().to_vec()
        })
        .unwrap();
        assert_eq!(s0, b"a");
        assert_eq!(s1, b"b");
        rt_array_free(got_texts);

        let long_texts = rt_array_new(2);
        assert!(rt_array_push(long_texts, rt_string_new(b"alpha-channel".as_ptr(), 13)));
        assert!(rt_array_push(long_texts, rt_string_new(b"beta-channel".as_ptr(), 12)));
        assert_eq!(rt_channel_send(ch, long_texts), 1);
        assert_eq!(rt_array_free_deep(long_texts), 1);

        let got_long = rt_channel_try_recv(ch);
        assert_eq!(rt_array_len(got_long), 2);
        let l0 = with_typed_ptr::<RuntimeString, _>(rt_array_get(got_long, 0), HeapObjectType::String, |p| unsafe {
            (*p).as_bytes().to_vec()
        })
        .unwrap();
        let l1 = with_typed_ptr::<RuntimeString, _>(rt_array_get(got_long, 1), HeapObjectType::String, |p| unsafe {
            (*p).as_bytes().to_vec()
        })
        .unwrap();
        assert_eq!(l0, b"alpha-channel");
        assert_eq!(l1, b"beta-channel");
        assert_eq!(rt_array_free_deep(got_long), 1);

        // Non-cyclic DAG [shared, shared] must succeed and produce two independent copies
        let shared = rt_array_new(1);
        assert!(rt_array_push(shared, RuntimeValue::from_int(42)));
        let dag = rt_array_new(2);
        assert!(rt_array_push(dag, shared));
        assert!(rt_array_push(dag, shared));
        assert_eq!(rt_channel_send(ch, dag), 1);
        rt_array_free(dag);
        rt_array_free(shared);

        let got_dag = rt_channel_try_recv(ch);
        let d0 = rt_array_get(got_dag, 0);
        let d1 = rt_array_get(got_dag, 1);
        assert_ne!(d0.to_raw(), d1.to_raw());
        assert_eq!(rt_array_get(d0, 0).as_int(), 42);
        assert_eq!(rt_array_get(d1, 0).as_int(), 42);
        assert_eq!(rt_array_free_deep(got_dag), 1);

        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_dict_tuple_object_enum_packed_arrays_and_wide_int() {
        use crate::value::collections::{rt_array_free_deep, rt_array_get, rt_array_len, rt_tuple_free, rt_tuple_get};
        use crate::value::dict::{rt_dict_free, rt_dict_get, rt_dict_len};
        use crate::value::objects::{
            rt_enum_discriminant, rt_enum_id, rt_enum_new, rt_enum_new_raw_f64, rt_enum_payload, rt_object_class_id,
            rt_object_field_count, rt_object_field_get, rt_object_free,
        };

        let ch = rt_channel_new();

        // Dict with list value + mutation isolation
        let dict = rt_dict_new(8);
        let k1 = rt_string_new(b"nums".as_ptr(), 4);
        let v1 = rt_array_new(2);
        assert!(rt_array_push(v1, RuntimeValue::from_int(10)));
        assert!(rt_array_push(v1, RuntimeValue::from_int(20)));
        assert!(rt_dict_set(dict, k1, v1));
        assert_eq!(rt_channel_send(ch, dict), 1);
        // Mutate original dict after send
        let k2 = rt_string_new(b"extra".as_ptr(), 5);
        assert!(rt_dict_set(dict, k2, RuntimeValue::from_int(99)));

        let got_dict = rt_channel_try_recv(ch);
        assert_eq!(rt_dict_len(got_dict), 1);
        let lookup_k = rt_string_new(b"nums".as_ptr(), 4);
        let got_v = rt_dict_get(got_dict, lookup_k);
        assert_eq!(rt_array_len(got_v), 2);
        assert_eq!(rt_array_get(got_v, 0).as_int(), 10);
        assert_eq!(rt_array_get(got_v, 1).as_int(), 20);
        free_transient_heap(lookup_k);
        rt_dict_free(dict);
        free_transient_heap(k1);
        free_transient_heap(k2);
        rt_array_free(v1);
        rt_dict_free(got_dict);
        rt_array_free(got_v);

        // Tuple (42, [7, 8])
        let tup = rt_tuple_new(2);
        let tup_list = rt_array_new(2);
        assert!(rt_array_push(tup_list, RuntimeValue::from_int(7)));
        assert!(rt_array_push(tup_list, RuntimeValue::from_int(8)));
        assert!(rt_tuple_set(tup, 0, RuntimeValue::from_int(42)));
        assert!(rt_tuple_set(tup, 1, tup_list));
        assert_eq!(rt_channel_send(ch, tup), 1);
        rt_tuple_free(tup);
        rt_array_free(tup_list);

        let got_tup = rt_channel_try_recv(ch);
        assert_eq!(rt_tuple_get(got_tup, 0).as_int(), 42);
        let got_tup_list = rt_tuple_get(got_tup, 1);
        assert_eq!(rt_array_get(got_tup_list, 0).as_int(), 7);
        assert_eq!(rt_array_get(got_tup_list, 1).as_int(), 8);
        rt_tuple_free(got_tup);
        rt_array_free(got_tup_list);

        // Object (struct) with class_id=17, 2 fields
        let obj = rt_object_new(17, 2);
        assert!(rt_object_field_set(obj, 0, RuntimeValue::from_int(123)));
        assert!(rt_object_field_set(obj, 1, RuntimeValue::from_float(3.25)));
        assert_eq!(rt_channel_send(ch, obj), 1);
        assert!(rt_object_field_set(obj, 0, RuntimeValue::from_int(-1)));
        rt_object_free(obj);

        let got_obj = rt_channel_try_recv(ch);
        assert_eq!(rt_object_class_id(got_obj), 17);
        assert_eq!(rt_object_field_count(got_obj), 2);
        assert_eq!(rt_object_field_get(got_obj, 0).as_int(), 123);
        let f_field = rt_object_field_get(got_obj, 1);
        assert_eq!(f_field.as_float(), 3.25);
        free_transient_heap(f_field);
        rt_object_free(got_obj);

        // Enum with tagged payload and enum with raw f64 payload
        let e1 = rt_enum_new(5, 2, RuntimeValue::from_int(88));
        assert_eq!(rt_channel_send(ch, e1), 1);
        free_transient_heap(e1);
        let got_e1 = rt_channel_try_recv(ch);
        assert_eq!(rt_enum_id(got_e1), 5);
        assert_eq!(rt_enum_discriminant(got_e1), 2);
        assert_eq!(rt_enum_payload(got_e1).as_int(), 88);
        free_transient_heap(got_e1);

        let raw_bits = RuntimeValue::from_raw(2.5f64.to_bits());
        let e2 = rt_enum_new_raw_f64(6, 1, raw_bits);
        assert_eq!(rt_channel_send(ch, e2), 1);
        free_transient_heap(e2);
        let got_e2 = rt_channel_try_recv(ch);
        assert_eq!(rt_enum_id(got_e2), 6);
        assert_eq!(rt_enum_discriminant(got_e2), 1);
        assert_eq!(rt_enum_payload(got_e2).to_raw(), 2.5f64.to_bits());
        free_transient_heap(got_e2);

        // Packed byte array and packed f64 array
        let bytes_arr = array_new_from_packed_bytes(&[1, 2, 255]);
        assert_eq!(rt_channel_send(ch, bytes_arr), 1);
        rt_array_free(bytes_arr);
        let got_bytes = rt_channel_try_recv(ch);
        assert_eq!(rt_array_len(got_bytes), 3);
        assert_eq!(rt_array_get(got_bytes, 0).as_int(), 1);
        assert_eq!(rt_array_get(got_bytes, 2).as_int(), 255);
        assert_eq!(rt_array_free_deep(got_bytes), 1);

        let f64_arr = array_new_from_packed_u64(&[0.1f64.to_bits(), (-4.5f64).to_bits()], gc_flags::F64_PACKED);
        assert_eq!(rt_channel_send(ch, f64_arr), 1);
        rt_array_free(f64_arr);
        let got_f64 = rt_channel_try_recv(ch);
        assert_eq!(rt_array_len(got_f64), 2);
        let f0 = rt_array_get(got_f64, 0);
        let f1 = rt_array_get(got_f64, 1);
        assert_eq!(f0.as_float(), 0.1f64);
        assert_eq!(f1.as_float(), -4.5f64);
        free_transient_heap(f0);
        free_transient_heap(f1);
        assert_eq!(rt_array_free_deep(got_f64), 1);

        // Wide signed i64 (HeapObjectType::Int)
        let wide_min = RuntimeValue::from_int(i64::MIN);
        let wide_max = RuntimeValue::from_int(i64::MAX);
        assert_eq!(rt_channel_send(ch, wide_min), 1);
        assert_eq!(rt_channel_send(ch, wide_max), 1);
        free_transient_heap(wide_min);
        free_transient_heap(wide_max);
        let got_min = rt_channel_try_recv(ch);
        let got_max = rt_channel_try_recv(ch);
        assert_eq!(got_min.as_int(), i64::MIN);
        assert_eq!(got_max.as_int(), i64::MAX);
        free_transient_heap(got_min);
        free_transient_heap(got_max);

        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_rejects_cycles_and_excessive_depth_without_overflow() {
        use crate::value::dict::rt_dict_free;
        use crate::value::objects::rt_object_free;

        let ch = rt_channel_new();

        // Mutual 2-cycle: a -> b -> a
        let a = rt_array_new(1);
        let b = rt_array_new(1);
        assert!(rt_array_push(a, b));
        assert!(rt_array_push(b, a));
        assert_eq!(rt_channel_send_checked(ch, a), CHANNEL_SEND_UNSUPPORTED_TRANSFER);
        rt_array_free(a);
        rt_array_free(b);

        // Self-referential dict
        let d = rt_dict_new(8);
        let k = rt_string_new(b"self".as_ptr(), 4);
        assert!(rt_dict_set(d, k, d));
        assert_eq!(rt_channel_send_checked(ch, d), CHANNEL_SEND_UNSUPPORTED_TRANSFER);
        rt_dict_free(d);
        free_transient_heap(k);

        // Self-referential object
        let obj = rt_object_new(9, 1);
        assert!(rt_object_field_set(obj, 0, obj));
        assert_eq!(rt_channel_send_checked(ch, obj), CHANNEL_SEND_UNSUPPORTED_TRANSFER);
        rt_object_free(obj);

        // Nesting beyond MAX_CHANNEL_GRAPH_DEPTH fails closed
        let mut chain = Vec::new();
        let mut cur = rt_array_new(1);
        chain.push(cur);
        for _ in 0..(MAX_CHANNEL_GRAPH_DEPTH + 4) {
            let parent = rt_array_new(1);
            assert!(rt_array_push(parent, cur));
            chain.push(parent);
            cur = parent;
        }
        assert_eq!(rt_channel_send_checked(ch, cur), CHANNEL_SEND_UNSUPPORTED_TRANSFER);
        for arr in chain {
            rt_array_free(arr);
        }

        // Channel remains open and functional after rejected sends
        assert_eq!(rt_channel_send_checked(ch, RuntimeValue::from_int(7)), CHANNEL_SEND_ACCEPTED);
        assert_eq!(rt_channel_try_recv(ch).as_int(), 7);
        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_cross_thread_lists_and_close_drain() {
        use crate::value::collections::{rt_array_free_deep, rt_array_get, rt_array_len};

        let ch = rt_channel_new();
        let worker = thread::spawn(move || {
            for i in 0..10i64 {
                let xs = rt_array_new(2);
                assert!(rt_array_push(xs, RuntimeValue::from_int(i)));
                assert!(rt_array_push(xs, RuntimeValue::from_int(i * 10)));
                assert_eq!(rt_channel_send(ch, xs), 1);
                rt_array_free(xs);
            }
            // Close right after sending — consumer must still drain all 10 buffered lists!
            rt_channel_close(ch);
        });

        worker.join().unwrap();
        assert_eq!(rt_channel_is_closed(ch), 1);

        for i in 0..10i64 {
            let got = rt_channel_recv(ch);
            assert!(got.is_heap());
            assert_eq!(rt_array_len(got), 2);
            assert_eq!(rt_array_get(got, 0).as_int(), i);
            assert_eq!(rt_array_get(got, 1).as_int(), i * 10);
            assert_eq!(rt_array_free_deep(got), 1);
        }
        assert!(rt_channel_recv(ch).is_nil());
        assert!(rt_channel_try_recv(ch).is_nil());
        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_10000_list_send_recv_loop_and_unconsumed_drop_zero_leak() {
        use crate::value::collections::{rt_array_free_deep, rt_array_get, rt_array_len};

        let ch = rt_channel_new();
        for i in 0..10_000i64 {
            let xs = rt_array_new(2);
            assert!(rt_array_push(xs, RuntimeValue::from_int(i)));
            assert!(rt_array_push(xs, RuntimeValue::from_int(i + 1)));
            assert_eq!(rt_channel_send(ch, xs), 1);
            rt_array_free(xs);

            let got = rt_channel_try_recv(ch);
            assert!(got.is_heap());
            assert_eq!(rt_array_len(got), 2);
            assert_eq!(rt_array_get(got, 0).as_int(), i);
            assert_eq!(rt_array_get(got, 1).as_int(), i + 1);
            assert_eq!(rt_array_free_deep(got), 1);
        }

        // Queue 64 nested lists and drop the channel unconsumed: pure Rust
        // packets free cleanly with zero Simple heap allocations retained.
        for i in 0..64i64 {
            let inner = rt_array_new(1);
            assert!(rt_array_push(inner, RuntimeValue::from_int(i)));
            let outer = rt_array_new(1);
            assert!(rt_array_push(outer, inner));
            assert_eq!(rt_channel_send(ch, outer), 1);
            assert_eq!(rt_array_free_deep(outer), 1);
        }
        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_cranelift_value_struct_deep_isolation_and_rejection() {
        use crate::value::collections::{rt_array_free_deep, rt_array_get, rt_array_len, rt_array_set};
        use crate::value::value_struct_layout::{
            read_struct_i64, register_value_struct_layout, unregister_value_struct_layout, write_struct_i64,
            ValueStructFieldLayout, ValueStructLayout,
        };

        const TEST_TYPE_ID: i64 = 0x0043_4853_5452;
        register_value_struct_layout(
            TEST_TYPE_ID,
            ValueStructLayout {
                display_name: "ChannelTestStruct".to_string(),
                fields: vec![
                    ValueStructFieldLayout {
                        name: "x".to_string(),
                        byte_offset: 0,
                        kind: ValueStructFieldKind::I64,
                    },
                    ValueStructFieldLayout {
                        name: "items".to_string(),
                        byte_offset: 8,
                        kind: ValueStructFieldKind::Tagged,
                    },
                ],
            },
        );

        let ch = rt_channel_new();
        let items = rt_array_new(2);
        assert!(rt_array_push(items, RuntimeValue::from_int(11)));
        assert!(rt_array_push(items, RuntimeValue::from_int(22)));

        let raw_ptr = unsafe { alloc_value_struct_raw(16, 0, TEST_TYPE_ID) };
        assert!(!raw_ptr.is_null());
        unsafe {
            write_struct_i64(raw_ptr as usize, 0, 99);
            write_struct_u64(raw_ptr as usize, 8, items.to_raw());
        }
        let struct_val = RuntimeValue::from_raw((raw_ptr as u64) | super::super::tags::TAG_HEAP);

        assert_eq!(rt_channel_send_checked(ch, struct_val), CHANNEL_SEND_ACCEPTED);

        // Mutate both scalar field and nested list in sender after send
        unsafe {
            write_struct_i64(raw_ptr as usize, 0, -5);
        }
        assert!(rt_array_set(items, 0, RuntimeValue::from_int(999)));

        let received = rt_channel_try_recv(ch);
        assert!(received.is_heap());
        assert_ne!(received.to_raw(), struct_val.to_raw());
        assert_eq!(rt_struct_type_id_of(received), TEST_TYPE_ID);
        let recv_base = (received.to_raw() as usize) & !7usize;
        let recv_x = unsafe { read_struct_i64(recv_base, 0) };
        let recv_items = RuntimeValue::from_raw(unsafe { read_struct_u64(recv_base, 8) });
        assert_eq!(recv_x, 99);
        assert_ne!(recv_items.to_raw(), items.to_raw());
        assert_eq!(rt_array_len(recv_items), 2);
        assert_eq!(rt_array_get(recv_items, 0).as_int(), 11);
        assert_eq!(rt_array_get(recv_items, 1).as_int(), 22);

        // A ValueStruct containing a closure field fails closed with status 3
        let closure = crate::value::objects::rt_closure_new(std::ptr::null(), 0);
        unsafe {
            write_struct_u64(raw_ptr as usize, 8, closure.to_raw());
        }
        assert_eq!(rt_channel_send_checked(ch, struct_val), CHANNEL_SEND_UNSUPPORTED_TRANSFER);

        // Self-referential ValueStruct fails closed with status 3
        unsafe {
            write_struct_u64(raw_ptr as usize, 8, struct_val.to_raw());
        }
        assert_eq!(rt_channel_send_checked(ch, struct_val), CHANNEL_SEND_UNSUPPORTED_TRANSFER);

        free_transient_heap(closure);
        assert_eq!(rt_array_free_deep(items), 1);
        assert_eq!(rt_array_free_deep(recv_items), 1);
        rt_channel_free(ch);
        unregister_value_struct_layout(TEST_TYPE_ID);
    }

    #[test]
    fn test_channel_concurrent_send_close_recv_zero_lost_messages() {
        use crate::value::collections::{rt_array_free_deep, rt_array_get, rt_array_len};
        use std::sync::atomic::AtomicUsize;

        for round in 0..200usize {
            let ch = rt_channel_new();
            let raw = ch.to_raw();
            let admitted = Arc::new(AtomicUsize::new(0));
            let barrier = Arc::new(Barrier::new(3));

            let send_admitted = Arc::clone(&admitted);
            let send_barrier = Arc::clone(&barrier);
            let sender = thread::spawn(move || {
                let channel = RuntimeValue::from_raw(raw);
                send_barrier.wait();
                for k in 0..16i64 {
                    let xs = rt_array_new(2);
                    assert!(rt_array_push(xs, RuntimeValue::from_int(round as i64)));
                    assert!(rt_array_push(xs, RuntimeValue::from_int(k)));
                    let ok = rt_channel_send(channel, xs);
                    rt_array_free(xs);
                    if ok == 1 {
                        send_admitted.fetch_add(1, Ordering::AcqRel);
                    }
                }
            });

            let close_barrier = Arc::clone(&barrier);
            let closer = thread::spawn(move || {
                let channel = RuntimeValue::from_raw(raw);
                close_barrier.wait();
                if round % 3 == 0 {
                    thread::yield_now();
                }
                rt_channel_close(channel);
            });

            barrier.wait();
            let mut received = 0usize;
            loop {
                let got = match round % 3 {
                    0 => rt_channel_recv(ch),
                    1 => rt_channel_recv_timeout(ch, 5_000),
                    _ => {
                        let mut out: i64 = 0;
                        if rt_channel_recv_checked(ch, &mut out) == CHANNEL_RECV_PRESENT {
                            RuntimeValue::from_raw(out as u64)
                        } else {
                            RuntimeValue::NIL
                        }
                    }
                };
                if got.is_nil() {
                    break;
                }
                assert_eq!(rt_array_len(got), 2);
                assert_eq!(rt_array_get(got, 0).as_int(), round as i64);
                assert_eq!(rt_array_free_deep(got), 1);
                received += 1;
            }

            sender.join().unwrap();
            closer.join().unwrap();
            assert_eq!(
                received,
                admitted.load(Ordering::Acquire),
                "round {round}: lost admitted message during concurrent send/close/recv"
            );
            rt_channel_free(ch);
        }
    }

    #[test]
    fn test_channel_rejects_class_pointer_inside_auto_value_struct() {
        use crate::value::value_struct_layout::alloc_typed_struct_raw;

        const CLASS_TYPE_ID: i64 = 0x0043_4C53_0001;
        let ch = rt_channel_new();

        // Allocate a registered class block (`RT_BASIC_CLASS_HEADER`, not a value struct).
        let class_ptr = unsafe { alloc_typed_struct_raw(16, CLASS_TYPE_ID) };
        assert!(!class_ptr.is_null());
        let class_val = RuntimeValue::from_raw((class_ptr as u64) | super::super::tags::TAG_HEAP);
        assert_eq!(rt_struct_type_id_of(class_val), CLASS_TYPE_ID);
        assert!(lookup_value_struct(class_val).is_none());
        assert!(lookup_raw_value_struct_info(class_val).is_none());

        // Unnamed ValueStruct (`nominal_type_id == 0`, `layout_desc == 0` -> `RT_SFIELD_AUTO`)
        // holding the mutable class pointer must fail closed with UnsupportedTransfer (3).
        let struct_ptr = unsafe { alloc_value_struct_raw(16, 0, 0) };
        assert!(!struct_ptr.is_null());
        unsafe {
            write_struct_u64(struct_ptr as usize, 0, class_val.to_raw());
            write_struct_u64(struct_ptr as usize, 8, 42);
        }
        let struct_val = RuntimeValue::from_raw((struct_ptr as u64) | super::super::tags::TAG_HEAP);
        assert_eq!(rt_channel_send_checked(ch, struct_val), CHANNEL_SEND_UNSUPPORTED_TRANSFER);
        assert_eq!(rt_channel_send(ch, struct_val), 0);

        // Replacing the class pointer with a valid string in the same RT_SFIELD_AUTO slot succeeds.
        let s = rt_string_new(b"auto-struct-ok".as_ptr(), 14);
        unsafe {
            write_struct_u64(struct_ptr as usize, 0, s.to_raw());
        }
        assert_eq!(rt_channel_send_checked(ch, struct_val), CHANNEL_SEND_ACCEPTED);
        let received = rt_channel_try_recv(ch);
        assert!(received.is_heap());
        let recv_base = (received.to_raw() as usize) & !7usize;
        let recv_s = RuntimeValue::from_raw(unsafe { read_struct_u64(recv_base, 0) });
        let bytes = with_typed_ptr::<RuntimeString, _>(recv_s, HeapObjectType::String, |p| unsafe {
            (*p).as_bytes().to_vec()
        })
        .expect("received string field");
        assert_eq!(bytes, b"auto-struct-ok");

        free_transient_heap(s);
        free_transient_heap(recv_s);
        super::super::sffi::memory::rt_free(struct_ptr);
        super::super::sffi::memory::rt_free(recv_base as *mut u8);
        super::super::sffi::memory::rt_free(class_ptr);
        rt_channel_free(ch);
    }

    #[test]
    fn test_channel_handle_aba_enum_registered_raw_f64_and_struct_rollback() {
        use crate::value::objects::{rt_enum_new, rt_enum_payload, rt_enum_register_raw_f64_payload};

        // P2-1: ChannelHandle verifies channel_id to prevent ABA reuse.
        let ch_outer = rt_channel_new();
        let ch_inner = rt_channel_new();
        let inner_id = rt_channel_id(ch_inner) as u64;
        let inner_raw = ch_inner.to_raw();

        assert_eq!(rt_channel_send_checked(ch_outer, ch_inner), CHANNEL_SEND_ACCEPTED);
        assert_eq!(rt_channel_try_recv(ch_outer).to_raw(), inner_raw);

        // Simulate ABA: construct a graph targeting `ch_inner`'s raw address with a stale channel_id.
        let stale_graph = RuntimeChannelGraph {
            envelope: RuntimeTransferEnvelopeV1::encoded_copy(TransferDomain::Parent, TransferDomain::Thread).unwrap(),
            root: ChannelGraphNode::ChannelHandle {
                raw: inner_raw,
                channel_id: inner_id + 999_999,
            },
        };
        assert!(stale_graph.materialize_for_target(TransferDomain::Thread).is_none());

        // P2-2: Registered raw-f64 enum without header flag preserves raw bits even when low bits == TAG_HEAP (0b001).
        const RAW_F64_ENUM_ID: u32 = 910_594;
        const RAW_F64_DISC: u32 = 7;
        rt_enum_register_raw_f64_payload(RAW_F64_ENUM_ID, RAW_F64_DISC);
        let raw_f64_bits: u64 = 0x3ff4_0000_0000_0001; // low 3 bits == 0b001 (TAG_HEAP)
        let e = rt_enum_new(RAW_F64_ENUM_ID, RAW_F64_DISC, RuntimeValue::from_raw(raw_f64_bits));
        assert_eq!(rt_channel_send_checked(ch_outer, e), CHANNEL_SEND_ACCEPTED);
        free_transient_heap(e);
        let got_e = rt_channel_try_recv(ch_outer);
        assert_eq!(rt_enum_payload(got_e).to_raw(), raw_f64_bits);
        free_transient_heap(got_e);

        // P2-3: Partial materialization failure rolls back previously allocated ValueStruct blocks.
        const ROLLBACK_TYPE_ID: i64 = 0x0052_4F4C_4C42;
        let failing_graph = RuntimeChannelGraph {
            envelope: RuntimeTransferEnvelopeV1::encoded_copy(TransferDomain::Parent, TransferDomain::Thread).unwrap(),
            root: ChannelGraphNode::Array(vec![
                ChannelGraphNode::ValueStruct {
                    nominal_type_id: ROLLBACK_TYPE_ID,
                    layout_desc: 0,
                    raw_bytes: vec![0u8; 16],
                    tagged_fields: vec![],
                },
                ChannelGraphNode::ChannelHandle {
                    raw: inner_raw,
                    channel_id: inner_id + 1,
                },
            ]),
        };
        assert!(failing_graph.materialize_for_target(TransferDomain::Thread).is_none());

        rt_channel_free(ch_inner);
        rt_channel_free(ch_outer);
    }

    fn build_crafted_actor_graph_packet(payload: &[u8]) -> Vec<u8> {
        let env = RuntimeTransferEnvelopeV1::encoded_copy(TransferDomain::Parent, TransferDomain::Actor).unwrap();
        let mut out = Vec::with_capacity(ACTOR_GRAPH_HEADER_LEN + payload.len());
        out.extend_from_slice(&env.encode().unwrap());
        out.extend_from_slice(&ACTOR_GRAPH_MAGIC);
        out.extend_from_slice(&actor_graph_checksum(payload).to_le_bytes());
        out.extend_from_slice(payload);
        out
    }

    #[test]
    fn actor_graph_wire_rejects_crafted_enum_and_value_struct_packets() {
        // 1. Tag 14 with out-of-bounds field offset (off = 8 for 8-byte struct).
        let mut oob_payload = Vec::new();
        oob_payload.push(14);
        oob_payload.extend_from_slice(&1i64.to_le_bytes()); // nominal_type_id
        oob_payload.extend_from_slice(&0u64.to_le_bytes()); // layout_desc
        oob_payload.extend_from_slice(&8u32.to_le_bytes()); // raw_len = 8
        oob_payload.extend_from_slice(&[0u8; 8]);
        oob_payload.extend_from_slice(&1u32.to_le_bytes()); // field_len = 1
        oob_payload.extend_from_slice(&8u32.to_le_bytes()); // off = 8 (OOB!)
        oob_payload.push(1); // Inline
        oob_payload.extend_from_slice(&RuntimeValue::from_int(7).to_raw().to_le_bytes());
        assert!(
            decode_actor_graph_bytes(&build_crafted_actor_graph_packet(&oob_payload), TransferDomain::Actor).is_none(),
            "tag-14 OOB offset must fail closed"
        );

        // 2. Tag 14 with unaligned field offset (off = 4 for 16-byte struct).
        let mut unaligned_payload = Vec::new();
        unaligned_payload.push(14);
        unaligned_payload.extend_from_slice(&1i64.to_le_bytes());
        unaligned_payload.extend_from_slice(&0u64.to_le_bytes());
        unaligned_payload.extend_from_slice(&16u32.to_le_bytes());
        unaligned_payload.extend_from_slice(&[0u8; 16]);
        unaligned_payload.extend_from_slice(&1u32.to_le_bytes());
        unaligned_payload.extend_from_slice(&4u32.to_le_bytes()); // unaligned!
        unaligned_payload.push(1);
        unaligned_payload.extend_from_slice(&RuntimeValue::from_int(7).to_raw().to_le_bytes());
        assert!(
            decode_actor_graph_bytes(&build_crafted_actor_graph_packet(&unaligned_payload), TransferDomain::Actor)
                .is_none(),
            "tag-14 unaligned offset must fail closed"
        );

        // 3. Tag 14 with duplicate field offset (off = 0 twice).
        let mut dup_payload = Vec::new();
        dup_payload.push(14);
        dup_payload.extend_from_slice(&1i64.to_le_bytes());
        dup_payload.extend_from_slice(&0u64.to_le_bytes());
        dup_payload.extend_from_slice(&8u32.to_le_bytes());
        dup_payload.extend_from_slice(&[0u8; 8]);
        dup_payload.extend_from_slice(&2u32.to_le_bytes());
        for _ in 0..2 {
            dup_payload.extend_from_slice(&0u32.to_le_bytes());
            dup_payload.push(1);
            dup_payload.extend_from_slice(&RuntimeValue::from_int(7).to_raw().to_le_bytes());
        }
        assert!(
            decode_actor_graph_bytes(&build_crafted_actor_graph_packet(&dup_payload), TransferDomain::Actor).is_none(),
            "tag-14 duplicate offset must fail closed"
        );

        // 4. Tag 14 with forged TAG_HEAP word (0x1001) smuggled in uncovered raw_bytes.
        let mut forged_heap_payload = Vec::new();
        forged_heap_payload.push(14);
        forged_heap_payload.extend_from_slice(&1i64.to_le_bytes());
        forged_heap_payload.extend_from_slice(&0u64.to_le_bytes()); // RT_SFIELD_AUTO
        forged_heap_payload.extend_from_slice(&8u32.to_le_bytes());
        forged_heap_payload.extend_from_slice(&0x1001u64.to_le_bytes()); // forged TAG_HEAP!
        forged_heap_payload.extend_from_slice(&0u32.to_le_bytes());
        assert!(
            decode_actor_graph_bytes(
                &build_crafted_actor_graph_packet(&forged_heap_payload),
                TransferDomain::Actor,
            )
            .is_none(),
            "tag-14 forged TAG_HEAP word in raw_bytes must fail closed"
        );

        // 5. Tag 14 with vtable bit set in layout_desc.
        let mut vtable_payload = Vec::new();
        vtable_payload.push(14);
        vtable_payload.extend_from_slice(&1i64.to_le_bytes());
        vtable_payload.extend_from_slice(&RT_STRUCT_LAYOUT_HAS_VTABLE_BIT.to_le_bytes());
        vtable_payload.extend_from_slice(&16u32.to_le_bytes());
        vtable_payload.extend_from_slice(&[0u8; 16]);
        vtable_payload.extend_from_slice(&0u32.to_le_bytes());
        assert!(
            decode_actor_graph_bytes(&build_crafted_actor_graph_packet(&vtable_payload), TransferDomain::Actor)
                .is_none(),
            "tag-14 vtable bit must fail closed"
        );

        // 6. Tag 13 (Enum) with sub-tag 0 (RawF64) WITHOUT RT_ENUM_FLAG_RAW_F64_PAYLOAD.
        let mut bad_enum_raw = Vec::new();
        bad_enum_raw.push(13);
        bad_enum_raw.extend_from_slice(&100u32.to_le_bytes());
        bad_enum_raw.extend_from_slice(&1u32.to_le_bytes());
        bad_enum_raw.extend_from_slice(&0u16.to_le_bytes()); // missing RAW_F64 flag!
        bad_enum_raw.push(0); // RawF64 sub-tag
        bad_enum_raw.extend_from_slice(&0x1001u64.to_le_bytes());
        assert!(
            decode_actor_graph_bytes(&build_crafted_actor_graph_packet(&bad_enum_raw), TransferDomain::Actor).is_none(),
            "tag-13 RawF64 without RT_ENUM_FLAG_RAW_F64_PAYLOAD must fail closed"
        );

        // 7. Tag 13 (Enum) with sub-tag 1 (Value) WITH RT_ENUM_FLAG_RAW_F64_PAYLOAD set.
        let mut bad_enum_val = Vec::new();
        bad_enum_val.push(13);
        bad_enum_val.extend_from_slice(&100u32.to_le_bytes());
        bad_enum_val.extend_from_slice(&1u32.to_le_bytes());
        bad_enum_val.extend_from_slice(&RT_ENUM_FLAG_RAW_F64_PAYLOAD.to_le_bytes());
        bad_enum_val.push(1); // Value sub-tag
        bad_enum_val.push(1); // Inline
        bad_enum_val.extend_from_slice(&RuntimeValue::from_int(5).to_raw().to_le_bytes());
        assert!(
            decode_actor_graph_bytes(&build_crafted_actor_graph_packet(&bad_enum_val), TransferDomain::Actor).is_none(),
            "tag-13 Value with RT_ENUM_FLAG_RAW_F64_PAYLOAD must fail closed"
        );

        // 8. Tag 13 (Enum) with unknown reserved flag bits.
        let mut bad_enum_flags = Vec::new();
        bad_enum_flags.push(13);
        bad_enum_flags.extend_from_slice(&100u32.to_le_bytes());
        bad_enum_flags.extend_from_slice(&1u32.to_le_bytes());
        bad_enum_flags.extend_from_slice(&0x0002u16.to_le_bytes()); // unknown flag bit
        bad_enum_flags.push(1);
        bad_enum_flags.push(1);
        bad_enum_flags.extend_from_slice(&RuntimeValue::from_int(5).to_raw().to_le_bytes());
        assert!(
            decode_actor_graph_bytes(&build_crafted_actor_graph_packet(&bad_enum_flags), TransferDomain::Actor)
                .is_none(),
            "tag-13 unknown flag bits must fail closed"
        );
    }

    #[test]
    fn actor_graph_wire_redacts_value_struct_tagged_pointers_and_roundtrips() {
        use super::super::collections::{rt_string_data, rt_string_free, rt_string_len};

        const STRUCT_TYPE_ID: i64 = 0x0052_4544_4143;
        // Layout: word 0 = RT_SFIELD_RAW64, word 1 = RT_SFIELD_TAGGED (3 bits per field at bit 3 + 3*idx).
        let layout_desc: u64 = super::super::value_struct_layout::RT_STRUCT_LAYOUT_PRESENT_BIT
            | ((RT_SFIELD_RAW64 as u64) << 3)
            | ((RT_SFIELD_TAGGED as u64) << 6);
        let ptr = unsafe { alloc_value_struct_raw(16, layout_desc, STRUCT_TYPE_ID) };
        assert!(!ptr.is_null());
        let text = rt_string_new(b"secret-ptr-test".as_ptr(), 15);
        let text_raw_bytes = text.to_raw().to_le_bytes();
        unsafe {
            write_struct_u64(ptr as usize, 0, 12345u64);
            write_struct_u64(ptr as usize, 8, text.to_raw());
        }
        let sv = RuntimeValue::from_raw((ptr as u64) | super::super::tags::TAG_HEAP);
        let wire = encode_actor_graph_bytes(sv, TransferDomain::Parent, TransferDomain::Actor)
            .expect("value struct with raw scalar + string field must encode");
        assert!(
            !wire.windows(8).any(|w| w == text_raw_bytes),
            "wire bytes must not contain sender's raw RuntimeString heap pointer"
        );

        let decoded = decode_actor_graph_bytes(&wire, TransferDomain::Actor)
            .expect("encoded value struct must decode cleanly");
        assert_ne!(decoded.to_raw(), sv.to_raw());
        let dec_base = (decoded.to_raw() & !super::super::tags::TAG_MASK) as usize;
        let dec_num = unsafe { read_struct_u64(dec_base, 0) };
        let dec_str = RuntimeValue::from_raw(unsafe { read_struct_u64(dec_base, 8) });
        assert_eq!(dec_num, 12345u64);
        assert_ne!(dec_str.to_raw(), text.to_raw());
        let len = rt_string_len(dec_str) as usize;
        let s_ptr = rt_string_data(dec_str);
        let got = unsafe { std::str::from_utf8(std::slice::from_raw_parts(s_ptr, len)).unwrap() };
        assert_eq!(got, "secret-ptr-test");

        assert_eq!(rt_string_free(text), 1);
        assert_eq!(rt_string_free(dec_str), 1);
        super::super::sffi::memory::rt_free(ptr);
        super::super::sffi::memory::rt_free(dec_base as *mut u8);
    }

    #[test]
    fn actor_graph_wire_preserves_none_variant_and_strips_sender_lifetime_enum_flags() {
        use super::super::collections::{rt_transient_array_scope_begin, rt_transient_array_scope_end};
        use super::super::objects::{rt_box_tagged_option_for_any, rt_enum_new, rt_enum_new_none};

        // 1. User enum variant named `None` carries RT_ENUM_FLAG_NONE_VARIANT and must survive round-trip.
        let none_variant = rt_enum_new_none(701, 0, RuntimeValue::NIL);
        let wire_none = encode_actor_graph_bytes(none_variant, TransferDomain::Parent, TransferDomain::Actor)
            .expect("rt_enum_new_none must encode cleanly");
        let dec_none = decode_actor_graph_bytes(&wire_none, TransferDomain::Actor)
            .expect("rt_enum_new_none must decode cleanly");
        let (dec_id, dec_disc, dec_flags) =
            with_typed_ptr::<RuntimeEnum, _>(dec_none, HeapObjectType::Enum, |ptr| unsafe {
                ((*ptr).enum_id, (*ptr).discriminant, (*ptr).header.reserved)
            })
            .expect("decoded none variant must be RuntimeEnum");
        assert_eq!(dec_id, 701);
        assert_eq!(dec_disc, 0);
        assert_eq!(dec_flags & RT_ENUM_FLAG_NONE_VARIANT, RT_ENUM_FLAG_NONE_VARIANT);
        assert_eq!(dec_flags & !WIRE_ENUM_FLAGS_MASK, 0);

        // 2. Per-call option boxed for `any` carries RT_ENUM_FLAG_PER_CALL_OPTION (sender-lifetime bit):
        //    must encode cleanly with sender-lifetime bit stripped on wire.
        let per_call_opt = rt_box_tagged_option_for_any(RuntimeValue::from_int(77));
        let wire_opt = encode_actor_graph_bytes(per_call_opt, TransferDomain::Parent, TransferDomain::Actor)
            .expect("rt_box_tagged_option_for_any must encode cleanly");
        let dec_opt = decode_actor_graph_bytes(&wire_opt, TransferDomain::Actor)
            .expect("rt_box_tagged_option_for_any must decode cleanly");
        let (opt_payload, opt_flags) =
            with_typed_ptr::<RuntimeEnum, _>(dec_opt, HeapObjectType::Enum, |ptr| unsafe {
                ((*ptr).payload, (*ptr).header.reserved)
            })
            .expect("decoded option must be RuntimeEnum");
        assert_eq!(opt_payload.as_int(), 77);
        assert_eq!(opt_flags & !WIRE_ENUM_FLAGS_MASK, 0);

        // 3. Scope-owned RuntimeEnum allocated inside transient scope carries HEAP_FLAG_SCOPE_OWNED:
        //    must encode cleanly with sender-lifetime bit stripped on wire.
        assert!(rt_transient_array_scope_begin());
        let scoped_enum = rt_enum_new(702, 2, RuntimeValue::from_int(99));
        let wire_scoped = encode_actor_graph_bytes(scoped_enum, TransferDomain::Parent, TransferDomain::Actor)
            .expect("scope-owned rt_enum_new must encode cleanly");
        assert!(rt_transient_array_scope_end());
        let dec_scoped = decode_actor_graph_bytes(&wire_scoped, TransferDomain::Actor)
            .expect("scope-owned rt_enum_new must decode cleanly");
        let (sc_id, sc_disc, sc_payload, sc_flags) =
            with_typed_ptr::<RuntimeEnum, _>(dec_scoped, HeapObjectType::Enum, |ptr| unsafe {
                ((*ptr).enum_id, (*ptr).discriminant, (*ptr).payload, (*ptr).header.reserved)
            })
            .expect("decoded scoped enum must be RuntimeEnum");
        assert_eq!(sc_id, 702);
        assert_eq!(sc_disc, 2);
        assert_eq!(sc_payload.as_int(), 99);
        assert_eq!(sc_flags & !WIRE_ENUM_FLAGS_MASK, 0);
    }
}
