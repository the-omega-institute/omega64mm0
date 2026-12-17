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
reserved names and formal binding rules. A name ending in `_witness` opens a
pair. The corresponding `_sound` must close it before the next witness.
Unpaired names without these suffixes are legal, as in the original profile.

Each theorem has exactly one premise, a board with 64 literal ok arguments.
Each conclusion must match the submitted text and unfold to the same board.
The premise is explicit. This inference cannot prove its own premise or an
arbitrary closed proposition. In [smoke.mm0](../tests/smoke.mm0),
`xor10 bad ok` selects ok, and `add110 bad ok bad bad` selects its second
argument. The [script](../tests/smoke.mm1) uses the given premise for each
conversion. Replacing any one selected ok with bad must fail.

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
