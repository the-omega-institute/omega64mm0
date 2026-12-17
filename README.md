# Omega64mm0

[K0 candidate judgments](spec/judgments.md) define the successor's acceptance
contract. Check its pinned inputs with `sha256sum -c spec/K0.sha256` from the
selected repository revision. The following commands run the prototype.

The [selector subset](spec/judgments.md#mm0-selector-computations) reads
standard stripped MMB proofs against [MM0 tables and transpose projections](spec/selectors.mm0).
All 33 operations have ground conversions. MM0 computes the step and hit guard
from borrow bits. Rust checks the operand domain and rejects overflow on a hit.
Use `target/release/omega64mm0-cli --selectors SOURCE.o64 TARGET.goal SPEC.mm0 PROOF.mmb`.
Success validates conversions with a fixed board premise. The Rust checker
also [normalizes](spec/judgments.md#ground-normalization) every conclusion
bit to ok in an empty environment, using only the ordered definitions.
The MM0 theorem retains its premise. Native closure and the original
release requirements still apply.
The [MMB reader](crates/omega64mm0-core/src/reader.rs) checks canonical
command encodings and declaration lengths. A failed read preserves its
input. The [prefix unifier](crates/omega64mm0-core/src/unify.rs) checks
ordered arguments, allocation identity, end position and hypothesis use.
The [proof machine](crates/omega64mm0-core/src/machine.rs) checks fresh
statement state and composes the steps from the first command through End.
It binds the resulting term and hypothesis to the declaration prefix and
checks the projection or all 64 conclusion bits on that same arena.
The [file checker](crates/omega64mm0-core/src/file.rs) binds the header,
both directories, declaration bodies and proof bytes to that ordered chain.
Acceptance requires at least one theorem and exact exhaustion of every
section. The [expression checker](crates/omega64mm0-core/src/text.rs)
matches the actual proof handles against the supplied definition bodies,
hypotheses and conclusions. It checks those expressions against the MM0
source in declaration order. The core fixes the two sorts, the three
primitive names, the ordered 64 board parameters and the all-ok premise.
For every output, reference and arithmetic theorem, Verus follows the
binary hypothesis handles through the matched text to 64 literal ok
constants. Each corresponding conclusion bit expands to that same value
in the checked definition library. A computed ok cannot replace a literal
in the premise. The MM0 statement still has one explicit hypothesis.
It rejects definition names that break token boundaries or shadow a
primitive, sort or formal. It reserves row, link and calc for theorem
prefixes. The CLI supplies term IDs in byte order of their names. The
core checks that this list covers the table exactly once and that all
term names are distinct. The core compares the renderer's candidate text
with the submitted bytes and checks the submitted MM0 itself. It requires
the exact 25,993 bytes of [selectors.mm0](spec/selectors.mm0) and checks
that term 128 ends there. This binds all 129 fixed terms, including unused
definitions. From term 129 onward the [board checker](crates/omega64mm0-core/src/board.rs)
derives declaration order and result applications from the typed graph and
goals. It checks all three reference slots. Only unreferenced literal pairs
for meet, and, or and xor use the fixed tables directly. All other rows
publish 64 named results. The final row must exhaust the term table.
The core checks each bit signature and matches output theorem names to
the supplied program nodes. It checks link names against earlier references
and recomputes each named arithmetic residue. The [witness checker](crates/omega64mm0-core/src/witness.rs)
checks both the ordered reference obligations and all 64 actual columns of
each link and arithmetic conversion. It checks the schedule of all ten traced
operations and binds their selected steps to the actual result applications
and definition bodies. For a supplied typed graph and goals, successful
file::verify implies input binding and arity on every row and the K0 result
relation for all 33 operations via [established](crates/omega64mm0-core/src/derivation.rs).
The 23 [board operations](crates/omega64mm0-core/src/board.rs) include both
six-channel operations.
The board proofs cover both Section 38.25 uniqueness routes, the two survivors
without direction, the reverse direction and the weakened shift example.
The proof follows the actual declaration stream without invoking the native
rule dispatcher. For count, eyes and shell the checker binds both arms of
each counter transition and proves the selected bit by induction on the
remaining input. For step and hit it binds all six sets of definitions
and the shared miss selector. The file checker reads the two constants
and all 28 union, sum, borrow and carry entries from the supplied MM0
definitions. Verus proves the resulting nine-bit ripple calculation and
six-channel decision without calling the native step helper. The CLI
still prechecks the input domain. The [input parser](crates/omega64mm0-core/src/input.rs)
proves that successful reads account for every byte of the supplied program
and goal buffers, including field boundaries, exact numerals, reference
masks and operation names. It limits each file to 512 KiB and 4096 rows.
The [verify_request entry](crates/omega64mm0-core/src/file.rs) connects
both parses, the exact submitted MM0 and the MMB to one witness for all
33 operations. The renderer cannot replace the parsed graph or goals.
Verus proves the two parses unique. Given the corresponding source
wiring, `section_38_25` derives each whole mask and the address
equivalences for the two routes from this same acceptance contract.
Verus also proves that expanding the submitted definitions directly gives
`ok` at every bit of every conclusion, including auxiliary theorems. The
[expansion rule](crates/omega64mm0-core/src/conversion.rs) uses no cached
projections. This property concerns closed bits in the selector subset.
The MM0 theorems still assume the all-`ok` board.
The core reports checked theorem and program row counts. CLI file selection,
reads, UTF-8 checks, renderer completeness and general MM0 soundness remain
external. Rust reconstructs the auxiliary order and checks each reference binding.
The fixed tables check both the digit and the carry or borrow for each column.
The [verified word witness](crates/omega64mm0-core/src/conversion.rs) binds
the modulo result, all incoming flags, the top flag and the argument index
for each arithmetic column. See the [operation map](README.zh-CN.md#mm0-生产路径)
for the remaining translation and composition assumptions.

[中文](README.zh-CN.md) · [Wire numbers](spec/catalog.json) · [MM0 vocabulary](spec/genesis.mm0)

The [K1 library entry](crates/omega64mm0-core/src/derivation.rs) checks the
33 closed rules against separate caller-selected nodes and goals.
The proof contains CLOSED and a count, followed by six words per row
(opcode, reference bits, three raw slots, XOR witness). Set bits 0 through
2 select earlier rows. The [examples](crates/omega64mm0-core/tests/cases.rs)
cover both singleton derivations. Use
`target/release/omega64mm0-cli --closed SOURCE.o64 TARGET.goal SPEC.mm0 PROOF.o64p`.
The source graph and ordered goals must be independently chosen. Words use
little endian. The separate `--conditional TARGET.goal SPEC.mm0` mode checks
only the canonical conversion with one open hypothesis per row.
The prototype invocation below does not use K1.
The [K2 coverage table](README.zh-CN.md#k2-生产证明) links all 33
rules to the postcondition on successful calls to check_closed. The
Verus proof starts with typed slices. Input decoding, choice of program
and targets, the toolchain and downstream adoption remain external.

Read the [kernel freeze policy](FREEZE.md) before changing the checker.
The prototype has no release status. Once frozen, a version stays immutable.
Only an explicitly authorized successor may change the kernel and it must
pass a new freeze review. [K5](https://github.com/the-omega-institute/omega64mm0/issues/10)
tracks the release evidence.

A new no_std Octarcon-64 checker. Build and test with `sh verify.sh`. Run
`target/release/omega64mm0-cli expected.goal program.mm0 program.o64p`.
Use the independent goals supplied by [omega64mmX](https://github.com/the-omega-institute/omega64mmX).
[omega64lang](https://github.com/the-omega-institute/omega64lang) emits both proof representations.

Each goal line contains a mnemonic, three unsigned decimal operands and a result.
Unused operands are zero. Native proofs contain little-endian u64 words.
Start with 0x0134364f304d4d4f and a count from 1 to 4096. Each row contains
the opcode, three operands and a change mask. Reject on the first mismatch,
invalid operation, missing or extra word, incorrect native result or invalid conversion.
The CLI also requires the exact canonical MM0 statements in order.

For input x and mask m each column selects d00, d01, d10 or d11. Reducing
these definitions produces x XOR m. A theorem converts one explicit hypothesis
about the result into an observation of this expansion. No logical axioms.
Instruction semantics are checked separately by native evaluation. The theorem
alone does not prove the arithmetic implementation or establish a physical law.
This profile does not parse arbitrary MMB. The science replay also runs the
reference MM0 compiler and C checker on the same target.

The Verus root covers native arithmetic safety, selected postconditions and
the relation between accepted proof words and caller targets. Legacy MM0
formatting and OS I/O remain external. See [host setup](.chrono-harness/USAGE.md).
The three hosts reuse the omegamm0 template at 35e5fed. Tool launchers fetch
the original binaries by pinned commit and check SHA-256 before use.
