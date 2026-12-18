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
checks all 64 result bits. The second checks both the result bit and outgoing
flag at every column. A term `addijk` or `subijk` selects argument number
`2*bit + flag` starting from zero. In the requested template only the
asserted pair has an ok argument. The
[script](../tests/smoke.mm1) uses the given premise for each conversion.

* For 56 + 8, bits 0 to 2 have input 000. Bit 3 has 110, bits 4 and 5
  have 101, and bit 6 has 001. The only set result bit is 6.
* For (2^64 - 1) + 1, bit 0 has 110 and bits 1 to 63 have 101.
  Each result bit is zero. Carry out of bit 63 is one.
* For 64 - 8, the borrow propagates from bit 3 through bit 5. The result
  is 56 and the final borrow is zero.
* For 0 - 1, all 64 bits are set and the final borrow is one.

## From the proof to a word

The [Verus lemmas](../crates/omega64mm0-core/src/columns.rs) are erased
before execution. For every pair of unsigned 64-bit operands and either
operation, `all_inputs` constructs the 64-bit residue and all 65 flags.
The first flag is zero. Column i consumes flag i and supplies flag i+1.
With M = 2^64, addition gives x + y = value + M * carry. Subtraction gives
x - y = value - M * borrow. Setting x to zero covers modular negation.
For a correctly wired board, `correct_columns_expand` shows that the
constructed word unfolds to 64 ok arguments.

In the other direction, `from_checked` starts from the successful
`verify_strict` postcondition. It takes two independently specified inputs.

1. For a fixed version, [reference::check](../crates/omega64mm0-core/src/reference.rs)
   checks the two selectors, 12 bitwise definitions and 40 arithmetic
   definitions against the expected wires. It checks the 12 bitwise names
   at slots 5 through 16. It checks all 16 combined names at slots 113 through
   128 against the three binary digits of the inputs. The selected name
   transfers to each canonical layout by `same_genesis`. It then reuses
   the MM0 file checker on the same layout
   and its proof. Verus proves that success establishes `table_sources`
   and a canonical reference with the compiled genesis prefix.
   [The text proof](../crates/omega64mm0-core/src/text.rs) uses the checked
   offset after definition 126. Its `same_genesis` lemma proves that all
   canonical files share the three primitive names and all 126 definition
   names and bodies. Extensions and theorems may differ. `same_tables`
   transfers this fact to each target. The [reference test](../crates/omega64mm0-core/tests/cases.rs)
   executes that check on the [actual prefix](genesis.mm0) and a separate
   meet proof. This execution is a required premise for these bytes. Verus
   does not evaluate the embedded file at proof time. A changed build must
   re-establish the premise. The kernel does not run the reference check
   on user requests.
2. For each request, the receiver supplies one canonical layout whose bytes
   equal the target, with the independently chosen sound row, operands and
   operation. `request` requires 65 binary flags with the first zero and one
   ok among the four arguments at each column. It assumes no result equation
   or correct intermediate flags. `checked_layout` and `same_text` establish
   that the kernel reads exactly the same names, definitions, premise, rows
   and theorem labels. The receiver need not supply a second proof stream.

For a target with the fixed prefix followed immediately by theorems,
[begin_rows](../crates/omega64mm0-core/src/text.rs) recovers the unread
suffix after definition 126 from a canonical layout. Starting at row zero,
`read_statement` consumes one externally spelled statement. Its name must
exclude a colon, its premise and conclusion must exclude dollar signs and
the conclusion must contain a space. The receiver also supplies the row
bound and the exact statement bytes followed by the remaining suffix.
This proves the actual label, the restored parenthesized conclusion and
the suffix for the next row. At row zero it rules out additional definitions
by the first byte. The checker still permits extensions in other targets.
The receiver must discharge these byte conditions for its own serialization
and relate each restored conclusion to `request`.

`from_text` recovers the definitions and the wired columns from these
spellings and the checked expansions. It proves the equations and uniqueness
of both the result and the flag sequence. The receiver must still prove that
its serializer produces the required layout and binds prior references, the
witness and the result to the original program. The proof does not construct
an MMB stream or establish compiler termination.

For example, replacing the first `add000 ok bad bad bad` of 56 + 8 with
`add000 ok ok bad bad` leaves an unused second ok. Using
`add001 bad bad ok bad` supplies an incoming one instead. Both new
conclusions can have valid MM0 proofs. Neither matches the original request.

## Bitwise requests

The three families begin at term IDs 5 (`meet`), 9 (`union`) and 13
(`xor`). At position i, the two original input bits pick the term at
`base + 2*x_i + y_i`. The candidate result bit fixes both arguments.
Zero uses `ok bad` and one uses `bad ok`. Replacing both with `ok` can
give a valid conversion but fails the independent request.

For any two u64 inputs, `columns::logic_from_checked` recovers the actual
accepted layout from `checked`. It requires the same-build reference
check and a canonical layout of that target with a specified row matching
`logic_request`. The proof reads all 64 calls in low-to-high order,
checks the selected definition's expansion and derives the whole word
as bitwise AND, OR or XOR. The request does not assume that equality.

An independent receiver must select the row, choose the family from the
source opcode, resolve earlier references and bind both arguments and the
candidate word to that request. In particular, `meet` and `and` share
one truth table and retain distinct source identities. The lemma does
not by itself establish compiler emission or acceptance of these rows.

## Multiplication from the selected definitions

For original words x and y, [product.rs](../crates/omega64mm0-core/src/product.rs)
selects the same checked layout and complete definition table as the final
addition. It masks the low and high halves of y without moving their bits.
For each half it starts at zero and scans the 64 bits from high to low.
Each step doubles the accumulator and adds x gated by the current bit.
Both operations use the expansion of the actual `meet` and `add` definitions.
For each column the selected argument p gives sum bit p/2 and carry p%2.
The word recurrence starts with carry zero and drops only the last carry.

Given `checked` and the same-build `established` reference,
`product::parts_value` proves that both folded words equal their respective
partial products modulo 2^64. The receiver must bind these two words in
order to a specific addition board using `request`. With that wiring,
`product::product_from_checked` recovers the unique final flags and the
residue of x times y. No product or intermediate flag is a premise of the
folds.

Verus proves the folds for every pair of words. The per-row MMB contains
the final addition only. For example, 6 times 7 and 42 plus 0 can share
that addition and proof. Source operation, original factors, references,
and exact board selection remain independent receiver obligations. This
result alone cannot certify the origin of a row or count as an MM0
derivation of all intermediate multiplication steps.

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
