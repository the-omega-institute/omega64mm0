# Omega64 verification layers

[Roadmap and acceptance](https://github.com/the-omega-institute/omega64mm0/issues/22)
tracks the three repositories. The current candidate implements the proof-checking
layer. The compiler, binding to the requested program, and independent delivery
have separate acceptance criteria.

```text
[Chosen spec/genesis.mm0] -- exact prefix ----------> [verify_strict]
                                                        ^      ^
[omega64lang] -- target.mm0 covering the request --------+      |
   ^       | -- proof.mm1 --> [mm0-rs compile -s] -- proof.mmb -+
   |       | -- program.rs -> [rustc] -> actual execution -----+
 .o64      |                                                   |
   |       +-- source identities and bindings --------+        |
   v                                                  v        v
[Independent request] -- expected graph --------> [omega64mmX acceptance]
[verify_strict] -- checked conversions with premise -------^
                   invalid proof or missing evidence -> no delivery
```

## Kernel

The layout follows the [original MM0 entry](https://github.com/the-omega-institute/omegamm0/blob/35e5fedc069c31c34f1402418543e4975ab48e3d/crates/omegamm0-core/src/lib.rs).
The [CLI](../crates/omega64mm0-cli/src/main.rs) reads bounded files. The
[core](../crates/omega64mm0-core/src/lib.rs) accepts byte slices. Only the
target and binary proof vary per check. The selected genesis must equal the
prefix compiled into the verifier. No caller may inject code, a result,
a declaration table, a proof callback or an intermediate machine state.

1. The core indexes the input. [text.rs](../crates/omega64mm0-core/src/text.rs)
   rechecks the entire text, including signatures, unique names, premise and
   conclusion formatting. Sorting supplies a candidate permutation. The order
   check establishes uniqueness.
2. [file.rs](../crates/omega64mm0-core/src/file.rs) checks directories,
   signatures, all statements and stream exhaustion. [reader.rs](../crates/omega64mm0-core/src/reader.rs)
   decodes bounded canonical MM0B commands.
3. [machine.rs](../crates/omega64mm0-core/src/machine.rs) starts a fresh
   statement and [unify.rs](../crates/omega64mm0-core/src/unify.rs) checks
   bindings. [conversion.rs](../crates/omega64mm0-core/src/conversion.rs)
   computes projections by unfolding definitions in declaration order.
   Successful checks establish the conditional conversions in the
   [genesis contract](GENESIS_CONTRACT.md).

## Cross-repository acceptance

A proof can be valid for a different specification. Replacing a reference to
row 0 with a literal 0 when that row evaluates to 0 can preserve a Rust result.
The receiver must reconstruct which question was asked and reject this change.
A theorem name alone cannot bind the graph. Altering the result and its XOR
change mask together also requires an independent operation check.

[omega64lang #56](https://github.com/the-omega-institute/omega64lang/issues/56)
owns same-source production, segmentation and self-hosting.
[omega64mmX #42](https://github.com/the-omega-institute/omega64mmX/issues/42)
owns independent question selection and replay. The
[33 operations](judgments.md), guards, two routes to 42 and execution
correspondence remain obligations. No acceptance follows from a successful
sample, a successful build or a pair of agreeing proof checkers.
