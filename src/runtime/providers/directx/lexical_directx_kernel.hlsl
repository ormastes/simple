// DirectX HLSL Compute Shader 5.0 32-byte block lexical candidate classifier.
// Produces identical 12 uint32 words per block as lexical_vulkan_portable.comp.

StructuredBuffer<uint> src_words : register(t0);
StructuredBuffer<uint> file_starts : register(t1);
StructuredBuffer<uint> file_lengths : register(t2);
StructuredBuffer<uint> file_block_prefix : register(t3);
RWStructuredBuffer<uint> out_blocks : register(u0);

cbuffer LexicalCB : register(b0) {
    uint file_count;
    uint total_blocks;
    uint _pad0;
    uint _pad1;
};

[numthreads(64, 1, 1)]
void cs_lexical_scan(uint3 gid : SV_DispatchThreadID) {
    uint block_id = gid.x;
    if (block_id >= total_blocks || file_count == 0u) {
        return;
    }

    uint lo = 0u;
    uint hi = file_count;
    while (lo + 1u < hi) {
        uint mid = lo + ((hi - lo) >> 1u);
        if (file_block_prefix[mid] <= block_id) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    uint file_idx = lo;
    uint local_block = block_id - file_block_prefix[file_idx];
    uint rel_offset = local_block << 5u;
    uint flen = file_lengths[file_idx];
    uint global_byte_base = file_starts[file_idx] + rel_offset;
    uint rem = (rel_offset < flen) ? (flen - rel_offset) : 0u;
    uint valid_bytes = (rem >= 32u) ? 32u : rem;

    uint m_sq  = 0u;
    uint m_dq  = 0u;
    uint m_bs  = 0u;
    uint m_h   = 0u;
    uint m_nl  = 0u;
    uint m_sl  = 0u;
    uint m_st  = 0u;
    uint m_br  = 0u;
    uint m_str = 0u;
    uint str_cnt = 0u;

    for (uint i = 0u; i < valid_bytes; i++) {
        uint byte_idx = global_byte_base + i;
        uint word = src_words[byte_idx >> 2u];
        uint b = (word >> ((byte_idx & 3u) << 3u)) & 0xFFu;
        uint bit = 1u << i;

        if (b == 0x27u) { m_sq |= bit; }
        else if (b == 0x22u) { m_dq |= bit; }
        else if (b == 0x5Cu) { m_bs |= bit; }
        else if (b == 0x23u) { m_h  |= bit; }
        else if (b == 0x0Au) { m_nl |= bit; }
        else if (b == 0x2Fu) { m_sl |= bit; }
        else if (b == 0x2Au) { m_st |= bit; }
        else if (b == 123u || b == 125u) {
            m_br  |= bit;
            m_str |= bit;
            str_cnt += 1u;
        }
        else if (b == 40u || b == 41u || b == 91u || b == 93u || b == 44u || b == 58u) {
            m_str |= bit;
            str_cnt += 1u;
        }
    }

    uint base = block_id * 12u;
    out_blocks[base + 0u]  = valid_bytes;
    out_blocks[base + 1u]  = m_sq;
    out_blocks[base + 2u]  = m_dq;
    out_blocks[base + 3u]  = m_bs;
    out_blocks[base + 4u]  = m_h;
    out_blocks[base + 5u]  = m_nl;
    out_blocks[base + 6u]  = m_sl;
    out_blocks[base + 7u]  = m_st;
    out_blocks[base + 8u]  = m_br;
    out_blocks[base + 9u]  = m_str;
    out_blocks[base + 10u] = str_cnt;
    out_blocks[base + 11u] = file_idx;
}
