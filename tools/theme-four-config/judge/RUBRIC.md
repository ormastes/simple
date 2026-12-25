# Scoring sheet for desktop UI themes (fixed before the first picture, 2026-12-23)

You judge still pictures of desktop UI themes. Each candidate has a neutral id. Judge only what a picture shows.
A score is an opinion; a defect is a claim that must name a picture and a place so that it can be checked.

## Scale, the same for every criterion
- 1-2 broken: unreadable, clipped, overlapping or missing parts.
- 3-4 amateur: works, but uneven and clearly unfinished.
- 5-6 competent: nothing wrong at first sight, several visible weaknesses.
- 7-8 professional: quality of a shipped commercial product, few small weaknesses.
- 9-10 best in class: nothing to improve that you can name.
Use whole numbers. Do not give 9 or 10 if you list a defect of severity 2 or 3 under that criterion.

## Criteria
1. hierarchy: is it clear what is primary, secondary, selected, disabled; does the eye find the main action and the title first.
2. spacing: rhythm of paddings and gaps, alignment of edges and baselines, optical centring of labels and icons, density.
3. typography: sizes, weights, line height, letter spacing, numbers, truncation, consistency of text styles.
4. colour: palette, accent use, contrast of text and of control edges, state colours, light and dark both.
5. material: quality of surfaces: glass or liquid translucency, edges, highlights, shadows, depth order, banding or dirt.
6. consistency: same radius, edge, shadow and state language across buttons, fields, lists, tables, menus, windows.
7. states: rest, hover, pressed, focus, selected, disabled, error are present, distinct and calm. Score only from pictures that show states.
8. motion: only for candidates with frame sheets (frames of one element at labelled times in ms): easing, duration, overshoot, start and end frames, things that jump or pop, exits. Otherwise null.

## Defects
List concrete defects, not praise. For each: candidate id, picture file, place (element and rough position),
what is wrong, severity (3 = harms use or looks broken, 2 = looks unprofessional, 1 = polish), and a proposed
fix as CSS or JS (property and value, or the kind of change). At most 12 per candidate, worst first.

## Output: JSON only
{"candidates":[{"id":"...","scores":{"hierarchy":n,"spacing":n,"typography":n,"colour":n,"material":n,"consistency":n,"states":n|null,"motion":n|null},"overall":n,"defects":[{"picture":"...","place":"...","defect":"...","severity":n,"fix":"..."}]}]}
"overall" is your own whole-number judgement from 1 to 10, not an average.
