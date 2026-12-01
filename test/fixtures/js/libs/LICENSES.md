# Third-party JavaScript library fixtures

Unmodified UMD builds from the npm registry (`npm pack <name>@<version>`),
loaded by `test/03_system/feature/js/libs/*_spec.spl` to check that each
library loads and runs in the Simple browser. Each fixture directory carries the upstream `LICENSE` file from the same npm
package (`react/LICENSE.react-dom` for react-dom; alpinejs ships none, so
`alpine/LICENSE` is the MIT text with the copyright line from the upstream
repository). `rxjs/rxjs.umd.min.js` also embeds a Microsoft tslib notice
(0BSD: "Permission to use, copy, modify, and/or distribute this software for
any purpose with or without fee is hereby granted"), which needs no copy
of its text. Only MIT, BSD and Apache-2.0 builds are checked in. d3 (ISC)
is not checked in, and three.js (MIT, 614 KB) is left out to keep the fixtures
small.

| Fixture | Package | Version | License |
|---|---|---|---|
| alpine/alpine.min.js (`dist/cdn.min.js`) | alpinejs | 3.17.5 | MIT |
| chart/chart.umd.min.js | chart.js | 4.6.2 | MIT |
| dayjs/dayjs.min.js | dayjs | 1.11.23 | MIT |
| handlebars/handlebars.min.js | handlebars | 4.7.10 | MIT |
| highlight/highlight.min.js | @highlightjs/cdn-assets | 11.12.0 | BSD-3-Clause |
| immer/immer.umd.production.min.js | immer | 9.0.21 | MIT |
| jquery/jquery.min.js | jquery | 3.8.0 | MIT |
| lodash/lodash.min.js | lodash | 4.18.1 | MIT |
| marked/marked.umd.js | marked | 18.4.0 | MIT |
| moment/moment.min.js | moment | 2.31.0 | MIT |
| mustache/mustache.min.js | mustache | 4.2.0 | MIT |
| preact/preact.min.umd.js | preact | 10.29.8 | MIT |
| react/react.production.min.js | react | 18.3.1 | MIT |
| react/react-dom.production.min.js | react-dom | 18.3.1 | MIT |
| rxjs/rxjs.umd.min.js | rxjs | 7.8.2 | Apache-2.0 |
| underscore/underscore-umd-min.js | underscore | 1.13.8 | MIT |
| vue/vue.global.prod.js | vue | 3.5.46 | MIT |
