# Text widget Usage uses an obsolete renderer call

- **Status:** FIXED — reconciled with `bug_db.sdn` (`fixed`) on 2026-12-11; header previously read: OPEN (P3) — fixing

The frozen Windows whole source-doctest campaign reports zero passes and one failure for `src/lib/nogc_sync_mut/tui/widgets/text.spl`: `text_render` expects two arguments, while its Usage passes three.

The actual renderer accepts `(TextWidget, Rect)`. Its existing `make_text_widget(content, style)` factory supplies the widget state. The smallest correction is to construct the widget using the already imported green foreground style and then render it into the existing 40-by-5 area. No renderer signature or implementation change is needed, and the functioning widget API must not be tagged in-development.

The focused regression should extract the actual Usage code and execute it in canonical same-file owner context. Verify five rendered rows, the padded first line, the green first-line style, and a blank trailing row. Preserve the original failing whole-run log as pre-fix evidence.

Fixed Usage verified once in the two-case source-extracted regression: 2 passed, 0 failed (20301ms). Implementation bodies unchanged. Evidence: build/verify/windows-whole-tests-20261130/tui-tracing-usage/fixed-1.log. Native devices, network collection, and MC/DC remain unqualified.
