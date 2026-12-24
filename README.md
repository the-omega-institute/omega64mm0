# Omega64mm0

The 0.2.0 candidate checks a [64-bit MM0 specification](spec/genesis.mm0)
and a stripped MM0B proof. No release is implied. The
[genesis contract](spec/GENESIS_CONTRACT.md) describes the supported subset.
The [architecture](spec/ARCHITECTURE.md) separates proof verification,
program identity, compilation and delivery. [中文](README.zh-CN.md)

Build with the [registered tools](.chrono-harness/USAGE.md) and run
`sh verify.sh --verify-only`. With mm0-rs and mm0-c available, replay the
[sample](tests/smoke.mm1) from the repository root.

```sh
mm0-rs compile -s tests/smoke.mm1 target/smoke.mmb
target/release/omega64mm0-cli verify --genesis spec/genesis.mm0 --target tests/smoke.mm0 --proof target/smoke.mmb --require-witness
mm0-c target/smoke.mmb < tests/smoke.mm0
```

The CLI reports eight conversions under a board of 64 ok bits. The examples
cover 56 + 8, MAX + 1, 64 - 8 and 0 - 1, including carry and borrow.
The [inline multiplication replay](spec/GENESIS_CONTRACT.md#inline-multiplication-with-the-fixed-genesis)
uses the original 126 definitions. It checks six conversions for three
rows. The last row references the first of two equal values. The
[current receiver](https://github.com/the-omega-institute/omega64mmX) accepts these three rows.
The separate [extended table](spec/GENESIS_CONTRACT.md#multiplication-column-candidate)
checks all 64 local input and output combinations and two boards for
6 times 7. The [whole-word theorem](spec/GENESIS_CONTRACT.md#from-columns-to-a-product)
covers every pair of 64-bit factors under the stated wiring conditions.
The production receiver still rejects this candidate suffix.

The CLI reads files
and passes their bytes to [verify_strict](crates/omega64mm0-core/src/lib.rs).
The library checks the selected prefix and proof without any program input.
The [33 operations and two routes to 42](spec/judgments.md) still require
production proofs and independent replay. Follow [the three-repository
roadmap](https://github.com/the-omega-institute/omega64mm0/issues/22).
