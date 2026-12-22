/* Kernel side of simpleos_heap_collect.h: roots, moment and report. Included at
 * the end of baremetal_stubs.c, only when the build defines
 *   SIMPLEOS_HEAP_COLLECT 1  collect when idle, or when the reserve is reached
 *                         2  the same, dead blocks filled with a pattern
 *                         3  pattern mode, and a collection after every event
 * Design: doc/05_design/simpleos_repaint_memory_region.md */
#include "../../common/simpleos_heap_collect.h"

extern char __data_start[] __attribute__((weak));
extern char __bss_end[] __attribute__((weak));
extern char __heap_start[] __attribute__((weak)), __heap_end[] __attribute__((weak));
extern char _stack_top[] __attribute__((weak));
extern int simpleos_fv_structs_registered __attribute__((weak));
extern int simpleos_packed_address_seen __attribute__((weak));

/* A host process that runs this kernel puts the end of its own stack here. */
uint64_t simpleos_heap_collect_stack_top;

#define HEAP_COLLECT_GROWTH (32ULL * 1024 * 1024) /* live growth worth a collection */
#define HEAP_COLLECT_QUIET_MS 250
#define HEAP_COLLECT_QUIET_POLLS 200000 /* without a clock */

static uint64_t heap_collect_starts[SIMPLEOS_COLLECT_BITS_WORDS(SIMPLEOS_BAREMETAL_HEAP_BYTES)];
static uint32_t heap_collect_pages[SIMPLEOS_COLLECT_PAGES(SIMPLEOS_BAREMETAL_HEAP_BYTES)];
static SimpleosCollector heap_collector = {
    .heap = &_heap_state, .starts = heap_collect_starts, .pages = heap_collect_pages,
    .pattern = SIMPLEOS_HEAP_COLLECT >= 2,
};

/* [from, to) without the heap and the two side tables. */
static unsigned heap_collect_globals(SimpleosCollectSpan *out, const char *from, const char *to)
{
    /* The records of the allocator and the collector own nothing. */
    const char *skip[5][2] = {
        {(const char *)&_heap_state, (const char *)(&_heap_state + 1)},
        {(const char *)&heap_collector, (const char *)(&heap_collector + 1)},
        {_heap, _heap + sizeof(_heap)},
        {(const char *)heap_collect_starts, (const char *)heap_collect_starts + sizeof(heap_collect_starts)},
        {(const char *)heap_collect_pages, (const char *)heap_collect_pages + sizeof(heap_collect_pages)},
    };
    unsigned count = 0;
    while (from < to) {
        const char *end = to, *next = to;
        for (int i = 0; i < 5; i++)
            if (skip[i][0] >= from && skip[i][0] < end) { end = skip[i][0]; next = skip[i][1]; }
        if (from < end) out[count++] = (SimpleosCollectSpan){from, end};
        from = next;
    }
    return count;
}

static const char *heap_collect_run_now(uint64_t *cycles)
{
    uint64_t saved[6], rsp, flags;
    __asm__ volatile("movq %%rbx,0(%0); movq %%rbp,8(%0); movq %%r12,16(%0);"
                     "movq %%r13,24(%0); movq %%r14,32(%0); movq %%r15,40(%0)"
                     :: "r"(saved) : "memory");
    __asm__ volatile("movq %%rsp,%0" : "=r"(rsp));
    if (simpleos_ap_entry_count != 0) return "refused-other-processors";
    if (&simpleos_fv_structs_registered && simpleos_fv_structs_registered)
        return "refused-struct-registry";
    if (&simpleos_packed_address_seen && simpleos_packed_address_seen)
        return "refused-packed-address"; /* rt_gui_draw_text ran: an address in 32 bits */
    if (!__data_start || !__bss_end || !__heap_start || !__heap_end || !_stack_top)
        return "refused-no-symbols";
    uint64_t top = 0;
    if (rsp >= (uint64_t)(uintptr_t)__heap_end && rsp < (uint64_t)(uintptr_t)_stack_top)
        top = (uint64_t)(uintptr_t)_stack_top;
    else if (rsp < simpleos_heap_collect_stack_top &&
             simpleos_heap_collect_stack_top - rsp < (64ULL << 20))
        top = simpleos_heap_collect_stack_top;
    if (top == 0) return "refused-unknown-stack";
    SimpleosCollectSpan roots[9];
    unsigned count = heap_collect_globals(roots, __data_start, __bss_end);
    roots[count++] = (SimpleosCollectSpan){__heap_start, __heap_end};
    heap_collector.stack = (SimpleosCollectSpan){(void *)(uintptr_t)rsp, (void *)(uintptr_t)top};
    roots[count++] = heap_collector.stack;
    roots[count++] = (SimpleosCollectSpan){saved, saved + 6};
    __asm__ volatile("pushfq; popq %0; cli" : "=r"(flags) :: "memory");
    uint64_t begin = _bm_rdtsc();
    SimpleosCollectStatus status = simpleos_collect_run(&heap_collector, roots, count, free);
    *cycles = _bm_rdtsc() - begin;
    if (flags & 0x200) __asm__ volatile("sti" ::: "memory");
    return status == SIMPLEOS_COLLECT_OK ? "ok" :
           status == SIMPLEOS_COLLECT_DAMAGED ? "refused-damaged-heap" : "refused";
}

static void heap_collect_field(const char *name, uint64_t value)
{
    _serial_puts_impl(name);
    serial_put_dec((int64_t)value);
}

/* Where the words lie that pattern mode wonders about: the block that holds each
 * one, by the caller that asked for it, and the start of its contents. */
static void heap_collect_print_finds(void)
{
    for (uint32_t i = 0; i < heap_collector.find_count; i++) {
        SimpleosCollectFind f = heap_collector.finds[i];
        uint64_t at = (uint64_t)((const char *)f.word - _heap);
        _serial_puts_impl(f.unaligned ? "[heap] find unaligned" : "[heap] find dead");
        heap_collect_field(" word=", (uint64_t)(uintptr_t)f.word);
        heap_collect_field(" value=", f.value);
        heap_collect_field(" target=", (uint64_t)(uintptr_t)(f.target + 1));
        heap_collect_field(" owner=", (uint64_t)(uintptr_t)f.target->free_next);
        if (at < _heap_state.used) {
            const SimpleosHeapBlock *b = simpleos_collect_find(&heap_collector, (size_t)at);
            const uint64_t *w = (const uint64_t *)(b + 1);
            heap_collect_field(" in=", (uint64_t)(uintptr_t)b->free_next);
            heap_collect_field(" span=", simpleos_reclaim_span(b));
            heap_collect_field(" at=", (uint64_t)((const char *)f.word - (const char *)w));
            for (int k = 0; k < 6 && (k + 1) * 8 + sizeof(*b) <= simpleos_reclaim_span(b); k++)
                heap_collect_field(k ? "," : " words=", w[k]);
        }
        _serial_puts_impl("\r\n");
    }
}

static uint64_t heap_collect_live_after;

static void heap_collect(const char *reason)
{
    static uint64_t longest;
    uint64_t before = heap_live, cycles = 0;
    const char *status = heap_collect_run_now(&cycles);
    uint64_t hz = _bm_tsc_frequency_hz(), us = hz ? cycles / (hz / 1000000 + 1) : 0;
    if (us > longest) longest = us;
    heap_collect_live_after = heap_live;
    _serial_puts_impl("[heap] collect reason=");
    _serial_puts_impl(reason);
    _serial_puts_impl(" status=");
    _serial_puts_impl(status);
    heap_collect_field(" us=", us);
    heap_collect_field(" cycles=", cycles);
    heap_collect_field(" longest_us=", longest);
    heap_collect_field(" before=", before);
    heap_collect_field(" after=", heap_live);
    heap_collect_field(" kept=", heap_collector.kept_bytes);
    heap_collect_field(" kept_blocks=", heap_collector.kept_blocks);
    heap_collect_field(" freed_blocks=", heap_collector.freed_blocks);
    heap_collect_field(" held_written=", heap_collector.held_written);
    heap_collect_field(" held_reached=", heap_collector.held_reached);
    if (heap_collector.pattern) {
        heap_collect_field(" unaligned=", heap_collector.unaligned);
        heap_collect_field(" unaligned_start=", heap_collector.unaligned_start);
        heap_collect_field(" held_stack=", heap_collector.held_from_stack);
    }
    if (heap_collector.page_bitmap) heap_collect_field(" pages=", heap_collector.pages_read);
    heap_collect_field(" held_owner=", (uint64_t)(uintptr_t)heap_collector.held_example_owner);
    _serial_puts_impl("\r\n");
    if (heap_collector.pattern) heap_collect_print_finds();
}

/* Pages [first, end) of the page allocator, one bit each in `bitmap`, page 0 first. */
void rt_baremetal_heap_collect_pages(int64_t bitmap, int64_t first, int64_t end)
{
    heap_collector.page_first = (uint64_t)first;
    heap_collector.page_end = (uint64_t)end;
    heap_collector.page_bitmap = (const void *)(uintptr_t)bitmap;
}

/* From here on new blocks may be freed; everything live now stays for good. */
void rt_baremetal_heap_collect_arm(void)
{
    int ok = simpleos_collect_arm(&heap_collector) == SIMPLEOS_COLLECT_OK;
    heap_collect_live_after = heap_live;
    _serial_puts_impl(ok ? "[heap] collect armed" : "[heap] collect refused: damaged heap");
    heap_collect_field(" mode=", SIMPLEOS_HEAP_COLLECT);
    heap_collect_field(" live=", heap_live);
    _serial_puts_impl("\r\n");
}

/* Called by the desktop loop between two events. `waiting`: input has arrived. */
void rt_baremetal_heap_collect_tick(int64_t waiting)
{
    static uint64_t quiet_since, polls;
    static int event_seen;
    if (!heap_collector.armed) return;
    uint64_t room = sizeof(_heap) - heap_live;
    int grown = heap_live > heap_collect_live_after &&
                heap_live - heap_collect_live_after >= HEAP_COLLECT_GROWTH;
    /* Too little left for the next large repaint: do not wait for a pause. */
    if (grown && room < sizeof(_heap) / 4 + HEAP_COLLECT_GROWTH) {
        heap_collect("reserve");
        return;
    }
    if (waiting) {
        event_seen = 1;
        polls = 0;
        quiet_since = _bm_uptime_ms();
        return;
    }
    if (SIMPLEOS_HEAP_COLLECT >= 3 && event_seen) {
        event_seen = 0;
        if (heap_live != heap_collect_live_after) heap_collect("event");
        return;
    }
    if (!grown) return;
    uint64_t now = _bm_uptime_ms();
    if (now ? now - quiet_since >= HEAP_COLLECT_QUIET_MS : ++polls >= HEAP_COLLECT_QUIET_POLLS)
        heap_collect("idle");
}
