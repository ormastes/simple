# Cold applications using a warm imported library

Set SIMPLE_WARM_LIBRARY_TEST_COMPILER to the absolute path of an admitted native self-hosted compiler, SIMPLE_WARM_LIBRARY_TEST_PROVENANCE to its canonical Stage 3 or 4 receipt, and SIMPLE_WARM_LIBRARY_TEST_TARGET to its runnable host target triple. Run the adjacent named SSpec under test/03_system/app/compiler/feature.

The scenario builds and runs three distinct projects. Each application prints its own label and a value returned by an imported function. The first and second builds must report a verified STORE and HIT for the same library key and payload. Editing the library must produce a distinct key and the edited value. Missing compiler evidence fails the scenario. The fresh application must finish native compile and link within 500 ms. The diagnostic flag reports a timing failure separately. The original Hello fixture has its own timing harness.
