# Zero-axiom 64-bit MM0 candidate

[genesis.mm0](genesis.mm0) fixes two sorts, three primitive terms and 126
definitions. Only `prop` is provable. The two constants `ok` and `bad`
have sort `bit`. The term `board` takes exactly 64 bits and returns a
proposition. Order is significant. There are no primitive arithmetic rules,
imports, axioms or closed theorems. The text is a standard MM0 subset.
The wire format is stripped MM0B v1.

## Definition unfolding

`low f t` selects f and `high f t` selects t. The truth tables, transpose
projections, sum, carry, borrow and combined columns are definitions.
The lexer and proof machine use the fixed sorts, term signatures and arities
of this profile. A different MM0 profile requires its own validation.
A suffix may declare binary bit definitions followed by at least one theorem.
Definitions may reference only earlier terms. The checker consumes the exact
prefix, canonical spaces and line breaks and the complete proof stream.
Identifiers use ASCII letters, underscores and digits subject to the profile's
reserved names and formal binding rules. A lone underscore is an anonymous
placeholder and cannot name a declaration. A name ending in `_witness` opens a
pair. The corresponding `_sound` must close it before the next witness.
Unpaired names without these suffixes are legal, as in the original profile.

Each theorem has exactly one premise, a board with 64 literal ok arguments.
Each conclusion must match the submitted text and unfold to the same board.
The premise is explicit. This inference cannot prove its own premise or an
arbitrary closed proposition. In [smoke.mm0](../tests/smoke.mm0) each example has two theorems. The first
checks all 64 sum bits. The second checks both the sum and outgoing carry
at every column. A term `addijk` selects argument number `2*sum + carry`
starting from zero. Only the asserted pair has an ok argument. The
[script](../tests/smoke.mm1) uses the given premise for each conversion.

* For 56 + 8, bits 0 to 2 have input 000. Bit 3 has 110, bits 4 and 5
  have 101, and bit 6 has 001. The only set result bit is 6.
* For (2^64 - 1) + 1, bit 0 has 110 and bits 1 to 63 have 101.
  Each result bit is zero. Carry out of bit 63 is one.

The example fixes incoming carries in the term names. The Rust fixture
independently checks column order and the linkage to the preceding carry.
This sample does not prove the linkage for arbitrary compiler output.
The receiver must verify the selected operands and linkage for each request.

## Resource and trust limits

Target bytes are limited to 16 MiB and proof bytes to 32 MiB. The checker
allocates bounded scratch space including 262144 unification slots. It sets
the proof work counter to 64 times the proof length. Failure to obtain a
successful judgment leaves the claim unproved. These limits do not establish
that all valid programs can be compiled or that every input fits a particular
machine. The upper layers must establish segmentation, termination and
the original resource budgets.

The verifier establishes facts about the supplied MM0 and MMB bytes.
The target choice, compiler, MM1 elaborator, external execution, physical
interpretation and upstream logic are outside that result. See the
[architecture](ARCHITECTURE.md) and [remaining obligations](judgments.md).
