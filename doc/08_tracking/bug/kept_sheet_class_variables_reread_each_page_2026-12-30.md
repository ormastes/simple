# A large style sheet that sets variables on a class is read again for every page

- **Status:** fixed, P2 (speed only; no wrong drawing seen). All 15 examples of the spec pass
- **Where:** `css_sheet_stands_alone` in `src/lib/gc_async_mut/gpu/browser_engine/`, used by `style/kept_sheet.spl`

## What happens

A sheet of 16 to 256 KB is read once and kept for the next page. Since #22460 this holds only when it sets variables on the root element or an id. A sheet that sets one on a class goes to main's page reader, and those rules are not kept, so each page reads the sheet again.

The theme sheets tracked here are not affected: all 9 tracked `.css` files in that size range are still kept. Pages of other sites can be. The cost in time was not measured.

## Reproduce

`bin/simple test test/01_unit/browser_engine/kept_sheet_isolation_spec.spl`: 10 of 14 pass. These fail:

- holds a bounded number of bytes when pages choose their own names
- drops the oldest rules of real pages when the bytes are used up
- reads a sheet once for pages that differ only in their text
- reads a sheet again for another size only when other media blocks apply

## Do not

Do not just drop the check. The rules of the page reader depend on the markup, and its filter changes the nodes: one page would get the rules of another.

## Repair

Way 1 below. The page reader still reads each page (it keeps its last sets and numbers them). `web_kept_page_rules` keeps the filtered rules under that number and all elements of the page with their attributes, and repeats the steps that write into the nodes. The reader also remembers what each `@media` prelude said, so another window with the same answers gets the same set.

## Ways to repair

1. Keep those rules under the whole element tree, and repeat the node steps for each page. About 50 lines, medium risk. By reading, it repairs three of the four.
2. The single reader of commit `c8f8e1c758` (PR #22456). It passes all 14, but replaces the design of #22460.
