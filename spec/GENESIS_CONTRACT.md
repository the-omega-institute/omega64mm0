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
   checks the bodies of all 126 definitions. These comprise two selectors,
   12 bitwise operations, eight reversed calls, 64 transpose selectors and
   40 arithmetic definitions. It checks the bitwise, reversed and transpose
   names at slots 5 through 88 and the combined arithmetic names at slots
   113 through 128. The selected names transfer to each canonical layout
   by `same_genesis`. It reuses the MM0 file checker on that layout and
   its proof. Verus proves that success establishes `table_sources`
   and a canonical reference with the compiled genesis prefix.
   [The text proof](../crates/omega64mm0-core/src/text.rs) uses the checked
   offset after definition 126. Its `same_genesis` lemma proves that all
   canonical files share the three primitive names and all 126 definition
   names and bodies. Extensions and theorems may differ. `same_tables`
   transfers this fact to each target. The [reference test](../crates/omega64mm0-core/tests/cases.rs)
   executes that check on the [actual prefix](genesis.mm0) and a separate
   meet proof. This execution is a required premise for these bytes. Verus
   does not evaluate the embedded file at proof time. A changed build must
   re-establish the premise. The pure `verify_strict` entry is independent
   of this check. A receiver can also call `reference::check` per request.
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
This proves the actual label, the exact premise `literal_board(64)`,
the restored parenthesized conclusion and the suffix for the next row. At row zero it rules out additional definitions
by the first byte. The checker still permits extensions in other targets.
The receiver must discharge these byte conditions for its own serialization
and relate each restored conclusion to `request`.

For any canonical layout with exactly 126 definitions, `fixed_theorems`
reconstructs the whole target as `GENESIS + theorems(t,0)`. Each statement
uses its actual label, the same board with 64 literal `ok` arguments and
the interior of its own conclusion. The suffix after the last statement
is empty. The proof takes no caller-supplied offsets. An extended target
requires a separate account of its extra declarations.

The [paired receiver](https://github.com/the-omega-institute/omega64mmX/blob/878fb2536e8669f21664f03f5ada138f4654167d/checks/rows/receive.rs)
selects this unextended profile. It checks the reference and the proof
against the same target. Its success contract binds the independent UTF-8
source, witness and sound labels, original operands, intermediate wiring
and generated Rust bytes. For two accepted graphs with identical target
bytes, `same_target` derives identical ordered operations, raw slots,
values and observations. Comments and numeral spellings can differ.
[The integration checks](https://github.com/the-omega-institute/omega64mmX/issues/42#issuecomment-7860856211)
used the same genesis bytes. Successful reception is conditional on
the supplied files. Generation for every valid graph, execution outside
the verified model and adoption of a release require separate evidence.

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

## Selection by all 126 definitions

On success, `reference::check` establishes `verified_prefix` for the
supplied layout and MMB bytes. In one complete library for that layout,
[fixed_definitions](../crates/omega64mm0-core/src/columns.rs) proves that
every definition at a slot from 3 through 128 expands to its expected
zero-based argument, within its arity. This includes definitions unused
by the supplied theorems.

For input bits x and y, `same` reverses the arguments of `xor` and selects
argument 1 exactly when x equals y. `noPair` reverses those of `meet` and
selects argument 1 exactly when at least one bit is zero. For row r and
column c in 0 through 7, transpose output 8r + c selects input 8c + r.
The full variable token matters. For example, `transpose8` selects `b1`
and rejects a substitution of `b10` in the reference layout.

The source operation can also be expressed using routed bitwise calls.
The receiver must establish which calls and operands the actual target
uses and that their wiring agrees with the source operation. The
definition result alone does not establish that correspondence.

## Inline multiplication with the fixed genesis

The [three statements and their witnesses](../tests/inline.mm0) and
[proof script](../tests/inline.mm1) start directly after definition 126.
This candidate reuses `meet`, `add` and `sum`. The extended table below
remains a separate comparison with a different statement boundary.

Apply the [column recurrence](#from-columns-to-a-product) to all 2,080
positions, including the diagonal. For each row, use one table across
all 64 stages. In the sound board, slot `8*U + 4*V + 2*A + C` contains

    ( meetUV ( addA0C ... ) ( addA1C ... ) )

exactly when some position needs that input. In both additions place
one `ok` at index `2*Z+D` and `bad` in the three other positions.
The branch selected by `meetUV` checks `A + U*V + C = Z + 2*D`.
Unused slots and slots 16 through 63 contain literal `ok`.
In particular, V = 0 adds zero for the entire stage. The initial carry
is zero, so every incoming carry at that stage is zero. Slots 1, 3, 9
and 11 (V = 0, C = 1) must be empty. Keep their four literal tokens.
Row 3 of the [4,096-row example](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7854340832)
uses all 12 remaining slots with factors 9503899755861107956 and
5096184999620234291.

At stage k, the witness uses `sumA(U*V)0` with the middle digit set
to the selected factor bit product. Its two arguments put `ok` at the
claimed result bit and `bad` at the other bit. The receiver must link
this choice to the sound slot for column k, follow each carry and
subtotal, and check exact slot coverage in both directions.

```text
times 6 7 0    -> row 0 -> 42
times 7 6 0    -> row 1 -> 42
times $0 3 0   -> row 2 -> 126 using row 0
```

Changing the last reference to `$1` leaves every value and the compiled
proof bytes unchanged. The receiver must still reject it for this source.
The [proof and counterexamples](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7854074093)
establish the word equality under the wiring conditions. The
[single-operation receiver](https://github.com/the-omega-institute/omega64mmX/issues/42#issuecomment-7854079372)
rejected the original first sound board at byte 27,644. The paired
receiver uses the [inline multiplication wiring](https://github.com/the-omega-institute/omega64mmX/blob/878fb2536e8669f21664f03f5ada138f4654167d/checks/rows/product.rs)
for this profile.

The [erased Verus proof](../crates/omega64mm0-core/src/columns/inline_product.rs)
`from_pair` uses the success contract of `verify_strict`, the same-build
reference check and a canonical layout of those target bytes. At row
`r` it reads the witness at `2*r` and the sound board at `2*r+1` from
one checked definition table. It derives each occupied slot equation
from the selected branch. Carry cancellation over the 2,080 connected
positions gives the low 64 product bits. The independently read witness
word equals that result.

For arbitrary u64 factors, `inline_product::construct_path` starts
at zero and uses the successive multiplier bits to select zero or
the multiplicand for each addition. It assembles the output from
the 64 emitted low bits. The product equality follows from the
connected columns. No proposed answer is required.

On the same canonical checked layout and reference, `characterize`
equates matching both conclusion bodies with existence of a wired
pair for those factors. `from_pair` recovers all carries, every
active subtotal bit and index, and all 16 table slots, including
the four forced omissions. Stage k reads only bits below 64-k of
its subtotal. Changing subtotal 64 preserves every connection,
so full equality of the stored subtotals does not follow.

The receiver must establish `pair` from the original request and the
target. This includes both board encodings, the initial zeros, all
intermediate links and exact slot coverage. The theorem does not bind
the source operands, labels or raw references by itself. It proves a
conditional result for accepted proofs and gives no exporter guarantee.

For the [canonical text](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7854292525),
either file determines the ordered multiplication graph given the same
prefix and initial values. This includes both raw reference tags. A
nonempty tail cannot encode that same graph. The [four empty slots](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7854340832)
bound the sound board body to 912 bytes. Each row number appears twice.
Compared with four digits per number, rows 0 through 999 save
`2 * (10 + 100 + 1000) = 2220` bytes across 4,096 rows.

For up to 4,096 multiplication rows and the 25,993-byte prefix the
[exact text bounds](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7854472669)
are 10,861,789 bytes for MM0 and 10,960,093 for MM1. The specified
renderer reaches both bounds by repeating row 4 of the same example,
`times 16020095195020047174 18076079143432273565 0`. Padding each
source line with a comment to 128 bytes including LF also exercises
the 524,288-byte input limit. The [generated Rust](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7854486115)
returned 4073561209690383854 on every row.

The [MMB bound](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7854292525)
of 28,751,687 bytes requires the stated record layout and command limits.
The actual 4,096-row multiplication proof uses 7,356,174 bytes. The
replay accounts for 237,475 direct expansions and 630,737 expansions
covered by saved conversions. The exporter still needs a general proof
of those limits. Production binding, mixed program bounds and time
and memory obligations remain open.

Replay the six conversions using the same tools as the smoke example.

```sh
cat spec/genesis.mm0 tests/inline.mm0 > target/inline.mm0
cat spec/genesis.mm0 tests/inline.mm1 > target/inline.mm1
mm0-rs compile -W -s target/inline.mm1 target/inline.mmb
target/release/omega64mm0-cli verify --genesis spec/genesis.mm0 --target target/inline.mm0 --proof target/inline.mmb --require-witness
mm0-c target/inline.mmb < target/inline.mm0
```

## Restoring division with the fixed genesis

The [MM0 statements](../tests/division.mm0) and [MM1 proofs](../tests/division.mm1)
use the original 126 definitions. The input rows are

```text
div 64 8 0
mod 64 8 0
quot 64 8 0
rem 64 8 0
div 0 2 0
mod 0 2 0
div 18446744073709551615 9223372036854775808 0
mod 18446744073709551615 9223372036854775808 0
quot 18446744073709551615 18446744073709551615 0
rem 18446744073709551615 18446744073709551615 0
quot $0 $2 0
rem $0 $2 0
```

Check the raw operands and both labels at each row. Accumulate a bitwise
OR from zero over all 64 divisor bits and require a final one. For
`quot` and `rem` also check this guard on the dividend and use a checked
subtraction of one, with no final borrow. Call the adjusted dividend N.
For `div` and `mod` use the original dividend as N.

Start with remainder R = 0. For k = 63 down to 0, shift R left one and
append bit k of N to get A. Require the old top bit of R to be zero.
Subtract the divisor y from A in 64 columns, starting with borrow zero.
For input bits a, b and borrow c, the `sub` table gives d and e with
a - b - c = d - 2e. Feed e to the next column. Let B be the final
borrow and D the 64 resulting bits. The next quotient bit is 1 - B.
Keep A if B = 1 and D otherwise. Use this remainder for the next step.

After j steps the input prefix P has P = Q*y + R and 0 <= R < y.
Appending a bit gives A <= 2*R+1 < 2*y. Also R <= P < 2^j before
the next step, so the shift fits for j < 64. The final borrow decides
whether one subtraction is needed. Updating Q to 2*Q + (1-B)
preserves the integer identity. After 64 steps return Q or R. For
`rem`, add one to R with final carry zero. This gives 1 <= R+1 <= y.
For example 64 and 8 give (8,0) or (7,8). Checking a wrapping product
alone would allow the false quotient 2^63 on 0 divided by 2.

For bit i let P = floor(N / 2^i), including that bit. The previous
quotient Q' satisfies P = Q'*(2*y) + A. Hence A = P mod (2*y) and
the restored remainder is P mod y. The proof of `trial` in
[division.rs](../crates/omega64mm0-core/src/columns/division.rs)
derives both identities and the subtraction equations at all 64 steps
from the checked entries. They apply to each division in `from_clock`
and to the adjusted N in `from_pair`. For i > 0 and y >= 2^63, P fits
in 63 bits. Both P mod (2*y) and P mod (2^64-1) then equal P.
For i = 0, N = 2^64-1 and y = 2^63, the first residue equals N and
the second equals zero. The compiler must handle that step separately.

The sound board uses slots 0..7 for `add` and 8..15 for `sub`, indexed
within each group by 4*a+2*b+c. Only argument 2*d+e is `ok`. Slots
16..19 hold `union` at offset 2*a+b, with `ok` at the selected bit.
Require every visited slot and no other slots. All unused entries through
63 are literal `ok`. The ordinary remainder also includes the final
subtraction of y or zero from A as selected by B. For a quotient, witness
position k reads the top-column `borrow` of step k, with `ok` at index
1 minus the claimed bit. For a remainder, it reads `sum` at the last
subtraction or positive increment, with `ok` at the claimed bit.

The erased [division proof](../crates/omega64mm0-core/src/columns/division.rs)
uses `from_pair` for a single row in a checked MM0/MMB pair. It requires
the fixed reference check, the same canonical target, both exact board
texts and their wiring. From the expanded entries it derives nonzero
operands where required, the integer identity at each prefix, absence of
shift overflow, the quotient and remainder bounds, and equality of all
64 witness bits with the selected result. The positive remainder equals
the divisor exactly on divisible inputs.

For all four operations, [construct](../crates/omega64mm0-core/src/columns/division/construct.rs)
builds a complete table from x, y and the choice of quotient or remainder
and ordinary or positive division. It requires y > 0 and, for positive
division, x > 0. The proof combines the same trial words as the clock
with the exact guard and adjustment words used by this operation.
On a checked canonical target under the fixed reference, `recover` proves
that every active word, guard, trial, slot and result matches this
construction. A quotient ignores the final adjustment word. Ordinary
division ignores the pre-decrement and the guard on x. The `characterize`
theorem gives both directions between existence of wiring and the input
conditions, row bounds and two constructed conclusion bodies.

The receiver must still bind the request to the original operation, row,
operands and references. It must establish the wiring and exact coverage
of used slots, including the two guard paths for positive division.
A conversion alone does not check this binding. The paired receiver
checks the [division wiring](https://github.com/the-omega-institute/omega64mmX/blob/878fb2536e8669f21664f03f5ada138f4654167d/checks/rows/division.rs).
Valid input coverage by the compiler is separate.
Use the six-conversion replay above with `division` in place of
`inline` for the 24 conversions.

## Euclidean clock with the same division entries

The [MM0 statements](../tests/tick.mm0) and [MM1 script](../tests/tick.mm1)
use two boards per row. Replay as for inline with `tick` in place of
`inline`. The six source rows request 1, 1, 8, 92, 3 and 1 steps.

```text
tick 0 2 0
tick 64 8 0
tick 55 34 0
tick 7540113804746346429 12200160415121876738 0
tick $2 $3 0
tick 18446744073709551615 1 0
```

Start at (a,b) = (x,y) with a zero counter. Require a first step.
For each step guard b with the union entries and use the 64 restoring
steps above with N = a and divisor b. Feed the final remainder R and
the old b into (a,b) = (b,R). Use the add entries to increment the
previous counter by one, starting with carry zero. Include the step
producing R = 0. Require the next divisor at the end to be zero.
For (55,34) the complete remainder sequence is 21,13,8,5,3,2,1,0.

The sound board is the exact union of visited slots for these guards,
subtractions and increments. Keep one copy of each distinct entry.
The witness board reads the 64 sum bits of the last increment. A receiver
must bind every step, the last increment, the original operands and
references. In particular, the same set of table entries cannot reveal
their order or multiplicity. The statement alone does not certify that
the supplied sequence is the requested clock.

For this wiring, `division::from_clock` proves that every non-final
remainder is positive, the last remainder is zero and each count equals
the number of divisions so far. The result is the Euclidean step count.
For each round k starting at zero, the checked counter starts at k and
satisfies the addition equation in each column. The divisor guard starts
at zero and takes the union of its current bit and each divisor bit, low
to high. Both facts follow from the selected entries in the shared board.
The receiver can therefore recover which increment and guard slots this
input requires without trusting a supplied counter or guard flag.
After the first step the operands are strictly ordered. For k further
steps their lower bounds are F(k+2) and F(k+1), starting with F(1) =
F(2) = 1. A tail of 92 steps would require at least F(94) =
19740274219868223167 in a 64-bit word. This gives an upper bound of
92 steps including the first. The fourth example attains it. The paired
receiver checks the [sequence of divisions](https://github.com/the-omega-institute/omega64mmX/blob/878fb2536e8669f21664f03f5ada138f4654167d/checks/rows/clock.rs).
This count does not bound the compiler work per division.

For every pair of 64-bit inputs with positive divisor, `clock::construct`
builds the complete wiring, including the exact 20 slots, from the inputs
alone. For a prefix P of the dividend and divisor D, the trial word
P mod (2D) equals twice the previous remainder plus the next bit. It fits
in 64 bits because it is at most P, even when 2D needs 65 bits.

On a checked canonical target with the fixed reference established,
`clock::characterize` gives a test for the existence of clock wiring.
It exists exactly when the divisor is positive, both rows exist and
their conclusion bytes match the constructed final increment and table.
The test is a specification. It gives no guarantee of MMB generation,
source selection or compiler resource use.

For two independently checked targets, [clock::identical](../crates/omega64mm0-core/src/columns/division/clock.rs)
compares any two clock rows with the same resolved operands. Each needs
its own canonical text, checked proof and complete clock wiring against
the fixed reference. The result, division history, guards, increments,
all 20 sound slots and both conclusion bodies then agree exactly. A visit
forces its slot value. A slot with no visit must be absent in both tables.
Only names from the fixed prefix occur in these bodies, so the targets
can have different extensions and row positions.

Equal step counts alone do not suffice. The first two examples both take
one step but use different subtraction entries. Conversely, the same
operands can come from different references. Check those against the
original graph and labels separately. The theorem does not identify
the two proof streams or establish that a compiler emits either one.

## Chinese remainders with checked addition and subtraction

Replay [these statements](../tests/crt.mm0) and [the proof script](../tests/crt.mm1)
as for inline, replacing `inline` with `crt`. The ten rows give 20 conversions.

```text
crt 0 0 0
crt 1 1 1
crt 2 2 2
crt 0 3 3
crt 1 0 4
crt 1 3 0
crt 2 3 4
crt $1 $3 $0
crt $2 $3 $4
crt $0 $0 $0
```

Use the same slots as restoring division. For each subtraction require
the final borrow to be one. Check x minus 3, y minus 4, z minus 5 and
the reconstructed word minus 60. Every addition needs final carry zero.
Start each word at flag zero and connect all 64 columns.

For each of the three moduli, use a separate proposed quotient q.
Double q to get d. For modulus 3 form d+q. For modulus 4 form d+d.
For modulus 5 form d+d and add q again. Add the original residue to
each multiple. Connect the three resulting words to each other.
The witness uses all 64 sum calls of the last addition for modulus 5.
The sound board contains precisely the slots needed for these ten
additions and four subtractions. Unused slots are literal `ok`.

For example, the row with residues (1,3,0) reconstructs 55 as
3*18+1, 4*13+3 and 5*11+0. Adding 60 preserves the residues but
115 minus 60 has no final borrow. Without the carry checks, modular
wraparound could also break an integer reconstruction. The expression
(40x + 45y + 36z) mod 60 gives a solution because each coefficient is
one modulo its own modulus and zero modulo the others. The difference
between any two solutions is divisible by 3, 4 and 5, hence by 60.
The range check leaves at most one.

For every residue triple in range, [`crt::construct_path`](../crates/omega64mm0-core/src/columns/division/crt.rs)
constructs the 14 words from this formula and the three quotients.
For a canonical layout of a checked target under the same reference,
`crt::characterize` proves that a wired pair exists exactly for the
valid inputs whose two conclusion bodies match this construction.
`from_crt` also recovers every intermediate word and all 20 slots.

The receiver must bind all three original slots, including references,
to both labels and check all intermediate wires against the same board.
Rows 5 and 7 give 55 through different source slots. The conversion
alone cannot distinguish these requests. Production adoption and the
all-input compilation proof remain open.

## Six-lane step and hit

Replay the [32 declarations](../tests/lanes.mm0) and their
[proofs](../tests/lanes.mm1) as for inline using `lanes`. Both operations
use the same 20 slots as restoring division. Number words from zero
within each row. Bind the three original operands x, y and z to the
[prime lanes](judgments.md#lane-rule), retaining all reference tags.

```text
step 0 0 1
step 0 0 0
hit 0 0 1
hit 0 0 0
step 511 1 1024
hit 511 1 1024
step 1024 511 1024
hit 1024 511 1024
step 0xf000000000000001 1024 1
hit 0xf000000000000001 1024 1
step $8 $4 $6
hit $8 $4 $6
step $0 $1 $0
hit $0 $1 $0
step 0 0 0x4000000000000
hit 0 0 0x4000000000000
```

1. Subtract 2^60 from y and z at words 0 and 1. Both must borrow.
   In lane i from 0 through 5, extract the ten bits at offset 10i
   as e, a and d respectively. Words 2+4i through 4+4i subtract 512
   from each digit. All three must borrow, including on a miss.
2. Word 5+4i subtracts d from e. Feed its last borrow to a running
   `union` starting at zero. Visit all six lanes. If the final bit is
   one, skip every increment and choose the low 60 bits of x.
3. Otherwise word 26+2i adds a to that lane's subtraction result.
   Require zero final carry. Word 27+2i subtracts 512 from this sum
   and must borrow. Choose the six sums in their original positions.
4. The final word is number 26 on a miss or 38 on a hit. For `step`
   add the high four bits of x in place to the chosen low 60 bits.
   For `hit` subtract the final union bit from one. The witness reads
   all 64 sum bits of this word. The sound board holds exactly the
   entries visited by these words and the six union calls.

For (511,1,1024) the second lane is short. The first lane would exceed
511 if incremented. The correct result is unchanged 511 with hit zero.
For (511,1,0) both operations must fail. For (0,0,1) and (0,0,0) the
two steps give zero, but the guards and hit results differ. Verifying
only an addition of zero cannot distinguish these paths.

The [erased proof](../crates/omega64mm0-core/src/columns/division/lanes.rs)
`lanes::from_pair` assumes the same checked target and proof, the
same-build reference, a canonical layout and the two wired boards.
It derives the input ranges, the equivalence between no accumulated
borrow and all six sufficient lanes, and the result of every word.
When all six lanes suffice, even a request for the hit bit requires
every increment to fit. The proof recovers each output digit of step and the original
four head bits.

Given just the three operands and operation, `lanes::construct_path`
builds all 27 or 39 words for every input in `lanes::domain`. The
prefix predicate tests every earlier extraction for a borrow. All
six input formats must pass even on a miss. Only a successful prefix
of length six enables the twelve increment and range words.

For any canonical layout of the checked target under the same
reference, `lanes::characterize` proves that some wired pair for
those operands and operation exists exactly when the domain holds
and the two conclusion bodies match the construction. `from_pair`
recovers the entire constructed path, including all seven prefix
flags, 65 flags per word and the exact 20 table slots. This does
not determine the original operands or reference tags from the bodies.

The receiver must bind the selected calls, all intermediate wires,
branch, exact slot occupancy and both labels to one checked layout.
A conversion alone does not check the order of visits. Production
adoption and valid input compilation remain open.

## Signed dot and Hamilton products

Replay the [36 declarations](../tests/hamilton.mm0) and their
[proofs](../tests/hamilton.mm1) as for inline using `hamilton`.
The first 15 rows request signed components. Two ordinary additions
provide distinct word references of value zero for the last row.

```text
dot 6 7 0
dot 2 21 0
dot 0x8000800080008000 0x8000800080008000 0
mulq 1 1 0
spin 1 1 0
mulq 0x100000000 0x10000 3
mulq 0x10000 0x100000000 3
spin 0x100000000 0x10000 3
mulq 0x1000000000000 0x800000000000 1
spin 0x800000000000 0x1000000000000 1
mulq 0x7fff8000ffff0001 0x80007fff0001ffff 2
spin 0x7fff8000ffff0001 0x80007fff0001ffff 2
dot 0x7fff8000ffff0001 0x80007fff0001ffff 0
mulq 0x8000800080008000 0x8000800080008000 0
spin 0x8000800080008000 0x8000800080008000 0
plus 0 0 0
plus 0 0 0
mulq $15 $16 $15
```

Read the four signed 16-bit lanes from most significant to least
significant. Use k = 0 with left conjugation for `dot`, the requested
k with left conjugation for `spin`, and the requested k without
conjugation for `mulq`. The receiver checks k < 4 and the original
three slots, including the literal zero in the unused dot slot.

For i = 0 through 3, pair lane i on the left with lane j = i XOR k
on the right. Number the 132 word operations from zero. The same
addition and subtraction entries as for division cover the entire row.

1. Start a fresh partial product at zero. For bit b from 15 down
   to 0, word 33i + 2(15-b) doubles the partial product. The next
   word subtracts at bit 15 and adds at all other bits. Its right
   input is the sign-extended left lane if bit b of the right lane
   is set, or zero otherwise. This gives the signed weight of the
   top bit even when the right lane is -32768.
2. Word 33i + 32 adds or subtracts the product at word 33i + 31
   from the preceding accumulator, initially zero. Subtract when
   both indices are nonzero and either equal or one of (2,1),
   (3,2), (1,3). Toggle that choice for a conjugated nonzero i.
3. The witness exposes the 64 sum bits of word 131. The sound
   board holds exactly the used arithmetic slots. Reconstruct every
   carry and borrow from the table, with a fresh zero at each word.

For example, the first two rows both produce 42. Their final
additions agree, but doubling and adding 6 along the bits of 7
visits different entries from doubling and adding 2 along the bits
of 21. Other pairs can share all entries. Check both original names
and all connections even when the table and result coincide.

The [erased proof](../crates/omega64mm0-core/src/columns/division/hamilton.rs)
`hamilton::from_pair` uses the same verified target, MMB, fixed
reference and canonical layout with the wired boards. It derives
every word result, the exact signed component in [-2^32,2^32],
its 64-bit residue and its signed decoding. At k = 0 with conjugation
the result is the dot product.

For arbitrary input words, either conjugation choice and any component
index below four, `hamilton::construct_path` builds all 132 words
from the two inputs, component and choice. A word can read only the
previous word and the previous accumulator. `hamilton::characterize`
proves the corresponding equivalence for the two conclusion bodies
and a wired pair in the same checked layout. `from_pair` recovers
the whole path and the shared arithmetic table, including unused
slots. A conjugated component zero and a dot product still need
separate labels. Production wiring, compilation for all valid inputs
and resource bounds remain separate obligations.

## Counting source digits

Replay the [42 declarations](../tests/counts.mm0) and their
[proofs](../tests/counts.mm1) as for inline using `counts`.
The input includes two distinct board references with equal values.

```text
count 2 0 0
count 0x8000000000000000 0 0
eyes 1 0 0
eyes 2 0 0
shell 16 0 0
shell 32 0 0
count 0 0 0
count 0xffffffffffffffff 0 0
eyes 0xf000000000000000 0 0
eyes 0xffffffffffffffff 0 0
eyes 0x0c00000000000000 0 0
shell 0 0 0
shell 42 0 0
shell 63 0 0
plane 63 1 0
plane 63 1 0
count $14 0 0
shadow 8 0 0
eyes $17 0 0
cell 2 7 0
shell $19 0 0
```

Use the same 20 sound slots as division. Every row has its own table.
For each operation visit the following digits in increasing index order.

| Request | Initial word | Number of visits | Update at visit k, starting at zero |
|---|---|---|---|
| count | 0 | 64 | Add input bit k |
| eyes | 30 | 30 | Subtract the union of input bits 2k and 2k+1 |
| shell | 0 | 3 | Require x < 64 and add input bit k+3 |

For eyes wire the two bits in that order to the union slot at
16 + 2*bit(2k) + bit(2k+1). Feed the bit read from that slot to the
subtraction. The four high bits are never read. Each update consumes
all 64 arithmetic columns starting with flag zero. Carry the resulting
word into the next update. Require every used slot and exclude any
other occupied slot. The witness checks all sum bits of the last update
using its input flags, including the borrows for eyes.

For any 64-bit count or eyes input and any shell input below 64,
`construct_path` builds the full sequence of words and the exact union
of visited slots from the input. The `characterize` theorem on a checked
canonical target with the fixed reference gives both directions between
existence of a wired pair and the input domain, row bounds and two
constructed conclusion bodies. Each accepted path matches the construction
including all 65 flags per step. No proof stream is generated by this lemma.

The [proof](../crates/omega64mm0-core/src/columns/division/counts.rs)
assumes the same checked target, fixed reference and canonical layout
as division, with the original opcode, input and wiring supplied by the
receiver. After n visits, count and shell equal the number of set bits
visited. Eyes equals 30 minus n plus the number of zero pairs visited.
The final flag of every update is zero. The witness therefore gives
the exact cardinality. In particular, eyes 1 and eyes 2 both return 29,
but require different union slots. Two identical plane results still
need distinct source references. Neither a table nor a result identifies
that reference. The paired receiver checks the [counting wires](https://github.com/the-omega-institute/omega64mmX/blob/878fb2536e8669f21664f03f5ada138f4654167d/checks/rows/counts.rs).
Compilation over all valid inputs remains open.

## Multiplication column candidate

[Product definitions](product.mm0) extend the fixed prefix for the
[opcode 23 experiment](https://github.com/the-omega-institute/omega64mm0/issues/24).
They belong to the instance suffix. The fixed genesis still ends at
`sub111`. Do not use a proof of the final addition to justify the factors.

Read the six digits of `mUVACZD` from left to right. U and V are factor
bits, A is the prior subtotal bit and C is carry in. Z and D claim the
new subtotal bit and carry out. Each definition returns its first argument
exactly when

    A + U*V + C = Z + 2*D.

`meetUV` chooses between adding 0 and adding 1. In either branch the
selected `add` argument has index twice the computed sum bit plus the
computed carry. Only slot `2*Z+D` contains `f`. For example, `m111001`
accepts 1 + 1*1 + 0 = 0 + 2*1. Reversing the two output bits selects
`m111010`, which returns `t`.

### Expansion of one slot

For a filled slot start with `mUVACZD ok bad`. Expand only the head of
the expression at each step. Each choice acts on the arguments of that
particular application.

```text
mUVACZD --> meetUV --> low/high --> addA(U*V)C --> sumA(U*V)C
         --> low/high --> carryA(U*V)C --> low/high --> ok or bad
```

Here `(U*V)` denotes the digit selected by `meetUV`. The
[expansion proof](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7853657277)
uses the same function to print definition bodies and unfold applications.
The printed bodies match the 30 relevant genesis definitions and all 64
product definitions. The eight successive trees have 11, 11, 5, 7, 7, 3,
3 and 1 nodes before sharing. The final leaf must be `ok`. For the
unused sound slots the literal `ok` needs no unfolding.

The [MMB replay](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7853769498)
compares each direct unfolding with the next tree. Reuse requires a
completed conversion of the same expression to `ok` in this declaration.
For example, changing the saved conversion at byte 45784 of the three-row
fixture from reference 17 to 18 fails even though both are conversions.
That check concerns the supplied proof. Checking the source references
requires the target text as well.

The 48 nodes count work in the unshared trees. The
[binary size bound](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7853432132)
of 28,363,527 bytes for 4096 rows requires the stated file layout, command
counts and encoded widths. The replay observed these on one full file.
Showing that the exporter meets them for every valid graph remains open.

### Conversion fixtures

The [statement](../tests/product.mm0) consumes all 64 cases in binary
order. The 16 matching tuples use `ok bad`. The 48 mismatches use
`bad ok` to check that they select the other argument. The
[proof](../tests/product.mm1) supplies only the usual all-ok board.
Run this separate MM0 replay after the build in the [README](../README.md).
The Rust workspace tests alone do not run the MM1 elaborator.

```sh
cat spec/genesis.mm0 spec/product.mm0 tests/product.mm0 > target/product.mm0
cat spec/genesis.mm0 spec/product.mm0 tests/product.mm1 > target/product.mm1
mm0-rs compile -W -s target/product.mm1 target/product.mmb
target/release/omega64mm0-cli verify --genesis spec/genesis.mm0 --target target/product.mm0 --proof target/product.mmb --require-witness
mm0-c target/product.mmb < target/product.mm0
```

Expect three conditional conversions, one for the table and two for the
6 times 7 instance. Switching the first `m111001 ok bad` to
`m111001 bad ok` in the script must fail strict compilation.

### From columns to a product

For stage k from 0 to 63, process columns i from k to 63.
Require U = x[i-k], V = y[k], A = 0 at stage zero and otherwise A =
Z[k-1,i]. Require C = 0 at i = k and otherwise C = D[k,i-1]. Keep
columns below k unchanged. Each cell must select success and every cell
must occur exactly once. The final bit at i is Z[i,i].

Multiplying the cell equation by 2^i and summing over i cancels consecutive
carries. The initial carry is zero. The last carry is checked and has
weight 2^64. Thus, modulo 2^64, stage k adds x * y[k] * 2^k to the
previous subtotal. Induction from zero gives x * (y mod 2^(k+1)) after
stage k. The 64 diagonal bits therefore determine x*y modulo 2^64 under
these wiring conditions.

The local theorem does not enforce those conditions. For example, swapping
`m110010` for `m010000` changes both a factor and the claimed sum. Both
select success. The receiver must check the chosen definitions, the
original source and raw references, all 2,080 positions, the connections
above and every result bit. The existing receiver expects theorem lines
immediately after genesis. The [mixed 4,096-row replay](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7852683390)
reproduces its rejection at byte 25,993, the first byte of the suffix.
The [statement recovery proof](../crates/omega64mm0-core/src/text.rs)
assumes the statement starts at that offset and derives 126 definitions.
For this candidate the receiver must first bind the entire product suffix
in order. It must recover the first statement after 190 definitions at
byte 31,113. Skipping an arbitrary 5,120 bytes cannot establish which
definitions the proof used.
Exact production binding and the full resource bounds remain open.

The [Lean 4.35.0 proof and replay](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7852504871)
give a whole-word result for this two-board contract. For every pair
of 64-bit inputs and every proposed word, `characterization` proves
that checked, correctly wired boards yielding the word exist exactly
when it is the product modulo 2^64. The proof constructs the subtotals
and carries and checks the final carry at index 64. `exact_occupancy`
relates occupied slots to the bit masks used to select them.
The local Boolean expansion theorem uses no axioms. The whole-word
theorems use Lean's `propext`, `Classical.choice` and `Quot.sound`.

Here `Boards.checked` means that each supplied application selects
success. `Bound` expresses the wiring, including the exact set of
occupied slots. Neither follows from the mere existence of an MMB file.
The replay compares the bytes of 30 genesis definitions and all 64
product definitions. The production receiver still has to establish
both predicates from the same verified bytes and independent request.

### Canonical multiplication programs

For a graph of 1 to 4096 `times` rows, each argument is a 64-bit literal
or a reference to an earlier row. Slot three is literal zero. The
[graph proof](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7853120692)
constructs the two boards from the resolved operands. `unique_render`
shows that exactly one pair satisfies both predicates. `no_rewiring`
proves that identical canonical MM0 bytes with the same initial prefix
determine the entire graph, including the raw references and all results.

The [script proof](https://github.com/the-omega-institute/omega64mm0/issues/24#issuecomment-7853204364)
uses the same names, premise and boards for MM0 and MM1. With the
25,993-byte genesis and 5,120-byte product extension, `twin_budget`
bounds both UTF-8 files. A pair of declarations costs at most 3,014
bytes. Its two MM1 proofs cost exactly 24 bytes more in total.

| File | Bound for n rows | Maximum at 4096 rows |
|---|---|---|
| MM0 | 31,113 + 3,014 n | 12,376,457 bytes |
| MM1 | 31,113 + 3,038 n | 12,474,761 bytes |

For example, let rows 0 and 1 multiply 6 by 7 and 7 by 6. Changing
`times $0 3 0` to `times $1 3 0` preserves the result 126 and produced
identical stripped MMB files. The MM0 and MM1 names must still change.
Check the independently chosen graph against the actual target.

These theorems cover a mathematical serializer for multiplication.
They do not prove that the production compiler emits these bytes, that
every script elaborates, or that the MMB, mixed programs and total cost
fit their budgets. The prefix length alone cannot establish its contents.

### Sharing identical applications

The example uses the stem `row0op23ref0x6y7z0`. It encodes the original
two literals, zero reference mask and zero unused slot. Require these
bytes from the independent request. Both boards use low coordinates first.

* Witness slot k applies `mUVACZD ok bad` to cell (k,k). Read Z as
  result bit k. In this example the set bits are 1, 3 and 5, giving 42.
* Sound slot `16*(k div 16) + 8*U + 4*V + 2*A + C` holds the same
  application for all cells (k,i) with i > k needing that input in the
  group. An unused slot must be the literal `ok`. A used slot must spell
  its own four inputs exactly and carry one pair of output digits Z,D.

The two conversions cover distinct obligations. Starting with a zero
subtotal, visit all 64 stages in order. At the diagonal use the witness,
then visit the higher columns in order using the sound slots. At every
visit derive UVAC from the two original factors and earlier outputs,
require the matching application and read Z,D from that occurrence.
After the last stage of each group compare the visited slots with the
occupied slots in both directions. This also catches unused extra claims.
Sharing works because for fixed UVAC the column equation has exactly one
pair Z,D. A missing lookup cannot use the literal `ok` as evidence.

```text
Original graph and checked prior results --> x,y --> UVAC for each visit
                                                       |
MM0 and MMB --> checked matching application ----------+--> read Z,D
                 |                                         |-- route to next visits
                 +-- bad equation --> reject               +-- diagonal Z --> result
Missing entry, wrong slot, wrong reference or extra entry --> reject
```

For example, deleting the first `m110010` application on the sound board
and leaving `ok` still permits a new conversion. That loses the input
needed at (0,1). A receiver must reject the missing entry. Conversely a
wrong Z can leave the slot index unchanged and must fail the MM0 check.
This replay tests the conversions. The receiver obligations above remain
separate from the pure kernel judgment.

## Resource and trust limits

Target bytes are limited to 16 MiB and proof bytes to 32 MiB. The checker
allocates bounded scratch space including 262144 unification slots. It sets
the proof work counter to 64 times the proof length in bytes.

For each accepted declaration, the next declaration starts with the
remaining counter. The first three primitives use no proof commands.
For each other successful declaration, the counter decreases by the
sum of the proof commands, the unification commands for every unfolded
definition, the unification commands in the consumed declaration prefix,
and the reduction cost. Command counts include the terminator. Operands
share their command's step, independent of their byte width. For example,
unfolding a definition consisting of a parameter reference and an end
command costs three steps including the unfold itself.

Reduction charges exactly one step per visited
node including the leaf. Each definition follows one path. Each theorem
follows 64 paths, charging shared nodes on each visit. For example, 64
paths of length two consume exactly 128 reduction steps. A budget of
127 runs out on the final column.

For a board whose 64 earlier children all normalize to ok, reduction
succeeds exactly when the incoming counter covers the sum of the 64
path lengths. For a board with a first bad column k, the threshold
is the sum through k inclusive. At or above it, reduction reports
`BadBit(k)` regardless of later columns. Below either threshold it
reports `Limit` with no steps left. These statements concern the
board reduction after proof execution and unification.

For an accepted file let P count the proof commands in the declaration
bodies, D the definitions and T the theorems. The public
[`proof_commands`](../crates/omega64mm0-core/src/file.rs) starts after
the two sort records. It skips the declaration headers and the five
trailing zero bytes. It counts each body terminator. Then
`D + T <= P` and `P + 2*D + 65*T <= 64*proof_bytes`. This includes
at least one unification command per declaration and a lower bound on
reduction. It implies the original `3*D + 66*T <= 64*proof_bytes`.
The public checker uses D >= 126 from the fixed prefix.

For the same MM0 and MMB, `file::sound` gives a final balance and
`file::account` gives an ordered sequence of charges including the
three initial zeroes. Each entry comes from a checked declaration.
Their sum plus that balance equals the initial allowance. For this
sequence, `file::threshold` proves that successive debits finish exactly
when the starting budget covers their sum. This theorem concerns the
recorded debits of a successful check. It gives no converse for running
the entire verifier on arbitrary bytes or with a different resource
policy. Parsing, allocation, I/O and elapsed time have separate costs.

Failure to obtain a successful judgment leaves the claim unproved.
These limits do not establish
that all valid programs can be compiled or that every input fits a particular
machine. The upper layers must establish segmentation, termination and
the original resource budgets.

The verifier establishes facts about the supplied MM0 and MMB bytes.
The target choice, compiler, MM1 elaborator, external execution, physical
interpretation and upstream logic are outside that result. See the
[architecture](ARCHITECTURE.md) and [remaining obligations](judgments.md).
