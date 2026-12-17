# Omega64 ground judgments, candidate 1

This is the K0 contract for a successor to the [prototype](../README.md).
[Catalog](catalog.json) supplies the opcode numbers and book revision.
[Genesis](genesis.mm0) supplies the four definitions for the conditional MM0 projection.
[Selectors](selectors.mm0) supplies the MM0 computation tables for the subset below.
No file grants release status. A consumer pins the exact bytes of these four files
using [the digest list](K0.sha256) from its independently selected commit.
Any change invalidates the corresponding checker, producer and replay evidence
until their effective inputs have been checked again.

## Judgment and authority

A caller selects a closed, ordered program P with 1 through 4096 nodes,
a fixed rule set S, and the expected ordered observations G. The caller also
binds the original source or its canonical typed representation. A node contains
its zero-based ordinal, opcode and three slots. Each used slot is a literal
word or an exact reference to a smaller ordinal. Unused slots are literal zero.
The source map binds each ordinal to its original line. Comments, spacing and
the numeric radix can vary. Source location is diagnostic, the ordinal and
literal/reference distinction are semantic. A different graph with equal values
needs a new target. The certificate cannot supply or extend S, P or G.

### Input bytes

The CLI bounds each file at 524288 bytes and checks UTF-8. The core
checks the byte limit again. LF ends a physical line. The final LF is
optional. Space, horizontal tab, form feed and CR separate fields.
Only a source line ignores bytes starting at its first #. Skip empty
source lines after this step. A source row has one exact OPS mnemonic
and three operands. Each operand is a nonempty decimal numeral, 0x
followed by hexadecimal digits of either case, or $ followed by the
decimal ordinal of a node. Count nodes from zero, ignoring skipped
lines. The three $ markers set mask bits 0, 1 and 2 independently.

Every goal line has one mnemonic and four decimal words. Preserve the
optional leading + on goal words. Leading zeroes do not change the
radix. Each digit extends the exact integer, rejecting overflow before
narrowing. Reject missing and trailing fields. Parsing can return an
empty sequence, but file acceptance requires at least one row. Only
the later binding checks resolve references and require prior nodes.

The input module proves that success accounts for the entire supplied
byte slice and at most 4096 emitted rows. The CLI reads the four bounded
files in argument order and checks UTF-8 on the first two before the
core runs. A file error can precede a syntax error in a different file.
File selection, these reads and encoding checks remain external.

### Four input buffers

The selector entry file::verify_request parses both original byte slices
inside the core. It lends the resulting nodes and goals to the renderer.
The renderer supplies candidate text, tables, a name permutation and
storage. It cannot supply replacement nodes or goals. Require equal length
and byte equality between the candidate text and submitted MM0. Bind
the actual submitted MM0 to the decoded rows, then check the actual MMB
against those declarations. Even matching text, tables and proof for
meet(0,0) cannot discharge meet(1,0) with the same result zero.

Success implies a single witness for the request. Its nodes and goals
parse from the two caller buffers. Its source is the submitted MM0.
The same witness satisfies accepted for the submitted proof, all row
judgments, fixed and generated declarations, unique names, boards and
established. The two reported counts equal the checked theorem count
and program row count. Their difference is the auxiliary count. This
contract is conditional on success and does not prove that the external
renderer can produce a derivation for every valid input.

The semantics of an opcode selects the first matching name in OPS, as
the executable loop does. The input::unique proof fixes line and token
boundaries, references and numeric values, then proves that any two
successful parses of the same buffers give equal node and goal sequences.
It makes no uniqueness claim about proof encodings or witnesses.
Given request and any parses of the same two input slices, file::request_rows
transfers the checked K0 judgments and counts to those parses.

For any occurrence of the specified wiring, file::section_38_25 derives
the whole masks and address predicates independently. For w below 64 the
interleaved graph selects precisely three base-four digits equal to 2.
The binary graph tests w/8 + w%8 = 7 and (w & (w >> 1)) = 0 across all
five adjacencies, including the join. This leaves 21 and 42. Requiring
w/8 > w%8 leaves 42, and reversing it leaves 21. With the weaker plane
in the shift example, both 40 and 42 survive before the shift. Both
programs give 1 after shifting. The proof requires the matching input
wiring and successful verification, with no expected output mask as a
premise. The fixed MM0 board hypothesis remains in force.

Use the following ground inference rules. All equalities below are exact.
The scope D is the sequence of conclusions already checked for this program.

1. **Literal.** The value of a literal is its exact unsigned value in W.
   Reject a value outside W before narrowing. A typed view checks the domain
   below. Converting layouts requires an explicit computation.
2. **Lookup.** Resolve reference j only by D[j], with j < length(D).
   Substitute that result only for the specified slot. Keep its original edge.
   Check the resulting word in the required view. No forward or self reference.
3. **Definition.** At i = length(D), instantiate only the rule S[P[i].op]
   on resolved slots. Verify all guards and every component of its defining
   relation below against the proposed result. Quantification over bits, lanes
   or cells covers *all* stated indices. Check intermediate witnesses from
   their premises. The verifier may reconstruct deterministic witnesses.
   No call to the producer's evaluator is a derivation rule.
4. **Introduction.** Append exactly (i, op, resolved slots, result) to D
   when the relation holds and the observation agrees with G[i]. The earlier
   nodes remain unchanged. A failing guard does not derive a successful result.
5. **Closure.** Start from the empty D. Accept only at exact end of both
   sequences and of the proof, with every node accounted for once. A claim
   about a set is extensional equality at all its points. A singleton claim
   requires the specified bit set *and every other bit clear*. No axiom,
   arbitrary assumption, sorry, external solver verdict or omitted step is a
   source of a closed judgment. A fresh request starts in an empty scope.

Induction on the prefix length proves the design invariant. Literals and
lookups have unique values by the bounds and the induction hypothesis. Each
partial relation below is single valued on its domain. Therefore each admitted
extension denotes precisely that node of P. Closure transfers the invariant to G.
K2 must still prove this for the production implementation. Distinguish an
invalid proof or target from an exhausted resource limit or unavailable input.
None can confer acceptance. Give the first failing ordinal and obligation when
available. The wire decoder, limits, executable, external pin selection and
toolchain must be accounted for separately.

**MM0 boundary for every row 1 through 33.** Given an explicit hypothesis
`observe(op,x,y,z,v)`, the MM0 projection may replace each output bit by
`dij` on its tail, where i is the input bit and j the change bit, low bit first.
The four definitions reduce to i XOR j. The change mask witnesses equality of
the terms exactly when x XOR mask = v. This leaves the original hypothesis open.
A closed native result requires rules 1 through 5 above for every row, including
the arithmetic. The standard checker verifies only the stated projection until
a separate derivation discharges its premise. Count each kind separately.

## MM0 selector computations

The caller fixes source P and expected G separately. The selector reader reconstructs
the specification from P and G, including a theorem name with ordinal, opcode,
reference flags and literal or reference slots. It checks resolved input bindings.
Rebuilding a certificate for an equal value with different wiring cannot change P.

Each of 64 positions is a selector taking arguments f and t. Low chooses f and
high chooses t. The first input selects a row and the second selects a column
of an MM0 truth table. For example, meet(x,y) selects meet00, meet01, meet10
or meet11 in binary order. Plane compares each selected position with same.
No11 conjoins five noPair results. A node reads earlier selector definitions
by ordinal. The definitions never read the proposed output. The only hypothesis
is the same board of 64 ok terms in every theorem. Each goal position applies
its selector to (ok,bad) for an expected zero or (bad,ok) for an expected one.
A wrong bit fails the conversion. No axiom or closed board theorem is provided.
The native closed judgment above remains separately required.

### Ground normalization

For every successful verify_request, file::expanded provides one ordered
library for the entire submitted selector file. Each definition body and
each conclusion spells the corresponding MM0 text. All applications have
the declared arity and use earlier arguments, even on unselected branches.
The proof specification conversion::expand reads no projection cache.
It expands a called definition in the prefix preceding that definition,
then follows the selected argument at a smaller node index in the caller.
Verus proves agreement with the reader's cached choices and direct
reduction to ok for all 64 bits of every output, link and step theorem.
The specification adds no run-time traversal. The result is conditional
on acceptance and does not prove that a renderer can emit every input.

The Rust reader additionally requires each of the 64 conclusion arguments
to reduce to the primitive ok without using a hypothesis, a proof step or
the producer's evaluator. This checks closed bit expressions. The standard
MM0 theorem still has its board hypothesis. Neither check introduces an
axiom that the board is provable.

The reader uses the same checked applications as the MMB declaration.
Term IDs 0 and 1 denote ok and bad, and ID 2 forms the board. For a
definition with n parameters, normalize its body to a parameter index
below n. A variable reduces to its index. Applying an earlier definition
with index j selects its argument j. Follow this argument to a strictly
earlier application until a leaf is reached. Never use a primitive bit as
a parameter or an unbound variable as a closed bit. Record a projection
only in the next empty slot. It must give the same value as substituting
any n actual bits in the body under the preceding projections.

For each theorem, including link and arithmetic obligations, start again
at each conclusion argument with no parameters. The first bad bit, invalid
projection, forward edge or exhausted budget prevents acceptance. Every
visited node including a leaf spends one unit from the existing proof
budget. The renderer provides one index slot per term. The core reuses
that vector for projections and allocates the definition directory.

The reader has ground conversions for all 33 operations subject to the
resource limits below. Addresses are
least significant bit first. For addition with propagate p = x XOR y, the
result bit is p XOR carry. The next carry selects x when p is zero and the
incoming carry otherwise. Subtraction complements y and starts with carry one.
The bit 63 carry out is discarded. Pinch, coherence, transpose and shifts use
fixed wiring, with out of range source positions wired to low.

For step and hit the fixed MM0 tables following transpose63 encode the
sum bit, outgoing borrow and outgoing carry of three bits in that order.
Each of six 10-bit lanes uses nine data bits. Start each subtraction x-z
with borrow zero and add y with carry zero. The OR of the six final borrows
is the miss bit. Hit inverts this bit. Step selects x on a miss and the
updated digits otherwise, preserving the top four bits and the separator
bits. A literal zero lane needs no subtraction or addition for that operand.
When a literal subtrahend bit equals the incoming borrow, the outgoing
borrow equals both regardless of x. For a reference the link theorem binds
all 64 bits of the earlier row. The lane definitions use the resolved bits.
The separate Rust domain check rejects noncanonical digits, high bits of
y or z and any updated digit above 511 on a hit, even for hit itself.
Neither this domain check nor the MM0 wiring reads the proposed result.

The file checker reads the ordered d, s, c, b and m definitions. Each
active subtraction has nine borrows and one union. Step also computes
nine difference bits per active subtraction and nine sum bits with eight
carries per active addition. A new lane resets borrow and carry to low.
Every result application has its own consecutive row and column name.
Only the shared miss selector can suppress an update. Hit uses its inverse
at column zero and low elsewhere.

The file reader checks the names and bodies of low and high (IDs 3, 4),
union (9 through 12), sum (89 through 96), borrow (97 through 104) and
carry (105 through 112). The reader obtains the 28 Boolean entries from
the bodies. It checks even unused rows. For the index 4x+2y+z, the sum
bit equals both x+y+z minus twice the carry and x-y-z plus twice the
borrow. When y equals z, the borrow is y. Otherwise it is the complement
of x. This proves the two short branches of the borrow selector.

For an n-bit suffix with incoming borrow b and carry c, ripple returns
the low n bits v and final flags B and C. The induction establishes
x-z-b+y+c = v + 2^n(C-B), 0 <= v < 2^n and B iff x < z+b.
With n=9 and b=c=0, union over the six B flags decides the miss.
Only on a global hit must all C flags be zero. The file reader computes
the ninth carry as a guard even though it has no result wire. It also
checks input digits after a miss. The CLI domain precheck and the
native step function are unnecessary premises for this file theorem.

### Arithmetic witnesses

IDs 113 through 128 are the four-argument MM0 definitions add000 through
add111 and sub000 through sub111. The suffix gives the two input digits
and incoming flag. The selected argument has index 2 times the result
digit plus the outgoing flag. Each calc theorem has one board of 64 such
columns, with ok in just the claimed position per column. Start with flag
zero, propagate it through all columns and check the final flag even when
discarding it for word reduction. The result row projects the chosen step
with arguments f f t t. Changing a proposed output cannot select that step.

The receiver reconstructs the trace from bound inputs. For times, add the
shifted first operand for each set multiplier bit from low to high. Emit a
zero term for an empty multiplier. For dot, spin and mulq, accumulate four
signed products in left lane order. Sign extend the multiplicand, subtract
the top multiplier bit, and apply the Hamilton and conjugation signs below.
For division, align by bit length with a minimum shift of zero, trial subtract
at every position down to zero, restore on borrow, and add the selected bit
or zero to the quotient. Positive division surrounds the relevant steps with
a decrement and, for rem, an increment. CRT accumulates weights 40, 45 and
36 and takes the remainder modulo 60. Tick repeats ordinary division and
increments the count through the final zero remainder.

Every referenced operand specialized to a value in these traces, a plane
mask or a dynamic shift has a link theorem checking the source row against
that value. The checker requires these and the calc theorems in source order
before all output theorems. Each conversion uses the same board premise.
Checking the complete ordered set is essential. MM0 checks the local column
equations. Rust binds the operands, chooses the trace and links consecutive
steps. The core checks the supplied graph against the goal operands.
For every source row the sequence contains exactly the required links in
slot order, followed by a nonempty consecutive block numbered from zero
for each arithmetic operation. Step, hit and plane link every reference.
Shifts link all references when the shift count is a reference. No other
operation may add an auxiliary theorem.

The production witness.rs checks the actual 64 applications of every
auxiliary conclusion against these records. A link at bit w requires
the precise r<source>w<w> name and the two leaves in the order given
by bit w of that earlier output. A calc at bit w requires the exact
add or sub term ID from the operands and incoming flag, and all four
leaves, with the only ok at the output digit and outgoing flag index.
These checks also apply at bit 63. They supplement the independent
normalization. For times and all four division operations the core also
checks the entire ordered arithmetic sequence from bound inputs, including
zero terms, restorations, quotient updates and both positive adjustments.
For dot, spin and mulq, consume the signed products in lane order with
the preceding accumulator. Require the negative weight of multiplier bit
15 and the signs of the Hamilton table and conjugation. For crt consume
the three weighted products and the division of their sum by 60. For
tick require the complete division at each Euclidean iteration and the
counter addition even on the last iteration. The next operands are the
previous divisor and the remainder computed independently by modulo.

For these ten operations, ordinary mod and crt use the penultimate step
(the remainder before updating the quotient). The others use the last
step. The result checker identifies the boundary in the ordered sequence,
checks the word and all 64 applications of the actual conclusion against
the supplied goal, and checks the referenced definition bodies against
the exact add or sub table suffix with arguments f f t t. These checks
prove conformance to the expansion rules.

Given the typed graph and goals, successful file::verify entails the
following via file::judgments. Each row has its graph opcode, bound
inputs and canonical arity. Each of these ten opcodes satisfies K0 meaning.
Follow the accepted declaration stream to the corresponding output theorem.
The schedule fixes a unique end for its group of operations. The selected
word must equal the value computed from the operands at that position.

For division the invariant is initial = q*y+r. Each trial halves the
bound on r. At the end r is below y. For positive division restore the
one removed from the dividend to the final remainder. For tick each
nonzero divisor contributes one count, including the last one. For times
the accumulated word plus the remaining weighted bits is invariant modulo
2^64. For signed lanes bit 15 contributes negative weight. Each of the
four contributions lies between -2^30 and 2^30, so the signed sum is
recoverable from its residue. For crt the weighted sum modulo 60 must
reduce to the three supplied residues. Changing 36 to 35 would turn
input (0,0,1) into 35 with residues (2,3,0).

The file postcondition established covers every row of all 33 operations.
It does not call check_closed or the native dispatcher. The readers share
the occurrence counter. The file reader checks step and hit separately.
The MM0 conversions retain their board hypothesis. The file theorem
does not establish CLI integration, equivalence to the entire serializer
or general MM0 soundness.

### Board judgments

For 1 through 6, 15 through 22, 24 through 29 and 32
check all 64 applications of the
output theorem. For a named result check its row and column, its
definition body and both arguments, then compare the selected bit to
the corresponding bit of the supplied goal. For a literal Boolean pair
the core requires direct table applications exactly when the row is
terminal. Check the table and suffix on all 64 applications in that case.

For plane and no11, derive each gate index from the inputs and address.
The last active gate is outermost. The chain ends in high applied to f
and t. For meet, and, or and xor check both occurrences of the right
operand and all four ordered table entries. For a shift check the source
column with its original literal or reference and require low outside
the word. A distance of 64 is invalid. The verifier checks the result
against these rules independently of conversion under the hypothesis.

The boards predicate follows both from successful file verification and
from the full native established relation. With the caller's interleaved
graph, it implies exactly bit 42. With the complement graph it implies
bits 21 and 42. Adding the direction selects 42 or 21 respectively.
Weakening the second plane of the shift example from (42,42) to (40,40)
retains 40 as well as 42, while both shifts by 42 give 1. The proofs
do not use an observed answer or the unrelated count row as a premise.

### Fixed wiring

For addition, subtraction and negation bind the ordered definitions
immediately before the result of each column. Negation uses zero as
the left operand. For subtraction invert the right selector using inv.
The par definition takes the XOR of the left and adjusted right bits.
Start carry at low for addition and high for subtraction. Subsequent
columns use the preceding carry. The result selects parity XOR carry.
When parity is high, propagate carry. Otherwise copy the left bit.
The carry after bit 63 is omitted from the file. Column 63 still checks
the incoming carry and the whole word relation includes the final flag.
The verified carry is the incoming word flag for addition and its
complement for subtraction.

Transpose is defined by the 64 projections transpose0 through transpose63
in selectors.mm0. These are exactly term IDs 25 through 88 after the
primitive terms and tables. Each takes 64 bit arguments in original order.
Projection 8r+c selects argument 8c+r. Every use supplies the input bits as
selectors applied to f and t in order. The verifier checks the declared
arity, the projection body, its argument position and the instantiated MMB.
Changing a definition changes the fixed specification and its digest.

Negation subtracts the input from zero. Zoom inserts six bits, shifts the
retained slots and reverses the top selector. Shadow keeps the high three
bits per slot. Cell copies the low coordinate and computes the upper three
bits by XOR. Conj XORs the upper coordinate into the low one. Domain checks
apply to the caller's bound inputs, including references, before translation.

On acceptance, each named output must match its actual projection,
ordered arguments and result digit. For transpose, check the selected
formal variable as well as all 64 arguments, even unused ones. For zoom
check the low six bits, the 54 shifted bits and four head bits separately.
Only bit 63 exchanges the two choices. Shadow retains bits 3 through 5
of each of the ten low slots and clears the four head bits. For cell and
conj check the exact source index of each argument to XOR. These per-bit
constraints entail the corresponding K0 whole-word relations.

Count reads all 64 selectors. Eyes counts the 30 negated pairwise ORs below
the head. Shell counts positions 3 through 5. For result bit w let s = 2^w.
State (j,n) processes input j after n ones modulo s. A zero keeps n, a one
increments it. Reaching s resets n and exchanges f and t because adding s
toggles bit w. When n plus the remaining length is below s, the selector is
low. Start at (0,0) with no exchange. Emit reachable states in ascending w,
descending j and ascending n, omitting the constant low cases. The names
ct<i>n<serial> use the row and the zero-based declaration order in that row.
The checker binds each arm to a strictly earlier definition or low.
It checks the original pin or both inputs of each eyes union and its
negation. For each live width the accepted tree starts at (0,0).
By induction on the remaining input, the selected arm computes the
parity of floor((n + remaining matches) / s). Crossing s adds one
to the quotient. A pruned state has quotient zero. Above the last
live width only low is valid. The checker independently compares the
whole output with K0 digits on the resolved input. These statements
use the supplied typed graph and the fixed interpretation of the gates.

Use stripped MM0B v1 from mm0-rs compile -W -s. Only public definitions and
single-hypothesis conversions are allowed. The core binds both streams to the
expected declarations. It limits MM0 to 16 MiB and MMB to 32 MiB. Each proof
or unification command consumes one unit from 64 times the file byte length.
Statement and unification workspaces are checked before each command against
262144 entries. Allocation success remains external.

The command tag's low six bits give the opcode. Its high two bits select
0, 1, 2 or 4 little-endian operand bytes. Use the shortest width, including
zero bytes for zero. A declaration length includes its tag and operand.
Reject a truncated encoding, excessive width, wrong declaration opcode or
length outside the available slice. Each successful command consumes exactly
its header. A successful declaration read returns its body and leaves the
following bytes untouched. A failed read leaves the cursor at the start of
that read. The production reader in reader.rs verifies these properties.

Start each declaration from an empty state. Initialize the formal arguments
of a definition in order. The proof machine in machine.rs commits an
application only after checking the live suffix of the proof stack. Each
argument must be an earlier bit expression. Preserve argument order and
save the new handle only on request.

The step contract relates the consumed bytes to the actual changes in the
arena, stack, hypothesis and heap. Congruence processes child zero first.
Unfolding must consume the whole stored definition. Never save a pending
conversion. A saved equality discharges only the identical ordered pair.
End requires the last byte and a single result. A theorem needs a board
proof and a board hypothesis. A definition needs a bit expression without
a hypothesis. Discard the state on failure.

For each prefix unifier start a new heap with exactly the supplied parameter
handles and one pending root. Match each term against the first pending
node, optionally save its handle and prepend its children in order. A
reference must name the same allocation. Once the queue empties UHyp can
transfer the supplied hypothesis once. End requires an empty queue and no
remaining hypothesis. The CLI provides one reusable array of at most
262144 handles for both live ranges. Each call resets their bounds.
The production unify.rs checks argument order and proves that every
successful unification consumes a prefix satisfying these rules for the
supplied arena, parameters, root and hypothesis.

The Verus contracts also cover reference
bindings, local stack decisions, projection substitution and ground
normalization on the supplied arena in conversion.rs.

The file checker accepts only the stripped MM0B v1 profile. Read the 48-byte
header with two sorts, no debug data, at least 129 terms and at least
one theorem. The counts must match the target. Partition the file into
term directory and bodies, theorem directory and bodies, then proof bytes.
Each directory has one eight-byte signature per entry. Its absolute offset
must equal the first unused byte in that section. Verify the argument and
result sorts, the statement kind, and zero padding to eight-byte alignment
between declarations. The last theorem ends exactly at the proof offset.

Start the proof stream with two empty sort declarations. Register the three
primitive symbols without bodies. Bind every remaining declaration against
the checked prefix. Save exactly the consumed unifier and its projection
for each definition. Theorems preserve both tables. Exhaust both directories
and data sections, leaving exactly five zero bytes in the proof stream.
The production file.rs verifies that success implies this ordered relation
for the supplied target and the expression checks below.

The production text.rs compares the first 25,993 bytes against the
compiled contents of selectors.mm0. Require the exact end of definition
126 (term ID 128) at that boundary. A shorter table or an edit to any
unused definition fails. Each expression is nonempty printable ASCII
without dollar signs or semicolons. A body cannot cross a line or
introduce a new declaration. The fixed selector preamble declares
provable sort prop, sort bit, terms ok and bad of sort bit, then board
with bit parameters b0 through b63 in order and result sort prop. The
first three term names must be ok, bad and board in that order. Require
the same board with exactly 64 ok arguments as the premise of each theorem.

Each definition names the matching term. A selector name starts with an
ASCII letter and continues with ASCII letters or decimal digits. Reserve
the two sorts, the three primitives and the parameters f and t. Reserve b
and b followed only by digits for indexed parameters. A wire such as b1w0
is distinct from b1. Reserve the prefixes row, link and calc for theorem
names.

After fixed term 128, derive one contiguous range per typed program row.
Scan the three masked reference slots of at most 4096 rows. Each active
slot points to an earlier row. Only opcodes 21 and 25 through 27 with
no references, zero third operand and no consumer have empty ranges.
For each such row the result names the fixed table for its two literal
input bits. Otherwise it names rIwW for row I and column W in order
from 0 to 63. The goal bit selects the order of ok and bad.

For counters, check the 30 nonzero and zero pairs first for opcode 6.
Require consecutive ct serials for each counter, one for every live
position across its power-of-two spans. For step and hit, consume the
six lane groups starting at the previous range end. For each sum column,
consume the inverse for subtraction or negation, then parity, carry
except on column 63, and the output. Other outputs are contiguous.
The final range ends exactly at the term count. This judgment binds
the generated names, their positions and the result text to the typed
inputs. The separate application judgments check the referenced bodies.

Term names must be pairwise distinct, including unused definitions. The
caller supplies a list of term IDs sorted by the bytes of their names.
Require exactly as many IDs as terms and check every index before use.
For each adjacent pair require a smaller byte at the first difference or
a proper prefix on the left. Transitivity gives strict order at every
pair of positions. Distinct IDs drawn from a range of the same size
cover that range. This proves uniqueness independently of the sort.
Clear the list before reusing its storage for projections. Check the MM0
and MMB declarations in their original order. The expressions must match
the source. Only the outer parentheses of a complete application are
omitted between dollar delimiters. Each theorem uses the same hypothesis
text and its own conclusion. Consume every line. Require the exact bit
signature for the MM0B term number. Match f and t in order for binary
definitions, b0 through b3 or b63 for wider definitions. Mark precisely
the unused parameters of low, high and transpose with underscores.

Require one final theorem per supplied source node, in order. Bind the row
number, opcode, reference mask and three raw operands to that node. Before
these theorems, check the supplied auxiliary sequence. For each link name
require the referenced slot and its actual earlier row. For each calc name
require the given row, step, sign and operands and recompute the residue
modulo 2^64. All decimal fields are canonical unsigned numbers. The renderer
supplies the auxiliary sequence, name table and reconstructed file for the
core to check. See Arithmetic witnesses for the additional checks on the
sequence and on the actual applications behind those labels.

On the same allocations used for binding, read each expected expression
in prefix order. Match variables f and t for two parameters or the exact
decimal b-index for wider declarations. Require a single space between
tokens, parentheses around applications and exact end. Each argument
refers to an earlier allocation. Reuse the unifier workspace for pending
children and closing parentheses. No expression is expanded into a string.
Table and wiring translation, allocation and the adequacy of these rules
for general MM0 remain outside this contract.

For a supplied statement and the ordered prefix of definitions, execute
must start fresh. Test the command budget before decoding even the first
operand. Every nonterminal step consumes a canonical prefix and feeds
its actual state to the remaining bytes. The final step must consume End
and leave no suffix. The CLI supplies argument storage without access
to the proof state. Check the length and overwrite every slot before use.

For each nonprimitive declaration, bind uses the same final arena, root
and optional hypothesis for statement execution and prefix unification.
Definitions require the ordered parameters 0 through n-1 and update only
their own projection. Theorems take no parameters and must independently
reduce all 64 conclusion bits to ok under the supplied projections. The
core then compares the actual terms to the expected MM0 text. This order
can report a reduction failure before a text mismatch on a doubly invalid
input. Execution, unification and reduction share the original budget.

## Primitive relations

W is the integers from 0 through M−1, M = 2^64. Use exact integer arithmetic
before any specified reduction. Bit i has weight 2^i, starting at 0.
B denotes a 64-bit set with bit i for member i. For matrices, i = 8r+c with
r,c in [0,7]. U3 and U6 are integers in [0,7] and [0,63]. A views W as a
four-bit head and ten six-bit slots starting at the low end. P in the table and Q below
are prime and quaternion word views. I is a signed i64 component represented
modulo M. Boolean results use words 0 and 1. All unspecified scalar slots
and results use W. In the examples MAX is M−1. Every omitted operand is
literal zero. A wrong value in the last column must fail the judgment for
the same operands. An invalid input admits no result.

| ID and arguments | Required result | Valid example | Invalid input or wrong value |
|---|---|---|---|
| 1 pinch(B) | retain exactly r=c | 3 → 1 | 3 → 3 |
| 2 coherence(B) | retain exactly r≠c | 3 → 2 | 3 → 1 |
| 3 transpose(B) | output at (c,r) equals input at (r,c) | 128 → 2^56 | 128 → 128 |
| 4 count(B) | cardinality | MAX → 64 | MAX → 63 |
| 5 zoom(A,U6) | flip bit 63, keep bits 60..62, drop oldest slot 9, move 0..8 up one and insert y at 0 | 0,1 → 2^63+1 | y=64 |
| 6 eyes(A) | number of zero base-four digits among the low 30 | 1 → 29 | 1 → 30 |
| 7 step(P,P,P) | next state or unchanged miss by the lane rule | 1,0,1 → 0 | 511,1,0 |
| 8 hit(P,P,P) | lane rule success bit with the same bounds as step | 0,0,1 → 0 | 511,1,0 |
| 9 dot(Q,Q) | I, sum of corresponding products | 1,1 → 1 | 1,1 → 0 |
| 10 spin(Q,Q,k) | I, component k of conjugate(x) times y | 1,1,0 → 1 | k=4 |
| 11 quot(x,y) | q in positive division | 64,8 → 7 | x=0 |
| 12 rem(x,y) | r in positive division | 64,8 → 8 | y=0 |
| 13 crt(x,y,z) | unique t in [0,59] with residues x,y,z mod 3,4,5 respectively, each residue canonical | 1,3,0 → 55 | x=3 |
| 14 tick(x,y) | y>0, number of Euclidean divisions through the first zero remainder | 55,34 → 8 | y=0 |
| 15 plane(U6,U6) | B of all w with (w AND x)=y, require y AND NOT x = 0 | 63,2 → 4 | 1,2 |
| 16 cell(U3,U3) | U6, 8(x XOR y)+x | 2,7 → 42 | x=8 |
| 17 shell(U6) | weight of floor(x/8) | 42 → 2 | x=64 |
| 18 conj(U6) | U6, x XOR floor(x/8) | 42 → 47 | x=64 |
| 19 no11() | B of all U6 with no adjacent ones in ordinary six-bit order | all slots 0 → 0x73700370737 | x=1 |
| 20 shadow(A) | keep bits 6j+3 through 6j+5 for j=0..9 only | 13 → 8 | 13 → 13 |
| 21 meet(B,B) | set intersection | 3,6 → 2 | 3,6 → 7 |
| 22 plus(x,y) | (x+y) mod M | MAX,1 → 0 | 0,0 → 1 |
| 23 times(x,y) | xy mod M | 2^63,2 → 0 | 3,4 → 7 |
| 24 minus(x,y) | (x−y) mod M | 0,1 → MAX | 0,1 → 1 |
| 25 and(x,y) | bitwise conjunction | 3,6 → 2 | 3,6 → 6 |
| 26 or(x,y) | bitwise disjunction | 3,6 → 7 | 3,6 → 5 |
| 27 xor(x,y) | bitwise unequal | 3,6 → 5 | 3,6 → 7 |
| 28 shl(x,U6) | x times 2^y mod M | 1,63 → 2^63 | y=64 |
| 29 shr(x,U6) | floor(x/2^y) | MAX,63 → 1 | y=64 |
| 30 div(x,y) | Euclidean q | 0,1 → 0 | y=0 |
| 31 mod(x,y) | Euclidean r | 64,8 → 0 | y=0 |
| 32 neg(x) | −x mod M | 1 → MAX | 1 → 1 |
| 33 mulq(Q,Q,k) | I, component k of x times y | 1,1,0 → MAX | k=4 |

### Lane rule

P has six base-1024 digits, low digit first for primes 2,3,5,7,11,13,
and a four-bit head. Require digits in [0,511], with zero heads on y,z.
Take e,d,a from x,z,y respectively. Check canonical format before guards.
If any e<d, step returns x and hit returns 0. Otherwise form e−d+a in
each lane. If any exceeds 511 neither result exists, even for hit.
Otherwise hit returns 1 and step packs the six results under x's head.

The stored denominator defines the guard. For N=1 stored 2/2 misses,
while its reduction 1/1 hits without changing N. Claiming equivalence
to the positive integer product test requires reduced rules and support
inside the chosen primes, or a separately proved encoding. Program claims
require the first enabled index and failure of every earlier guard.
On input 1 the list [2/1,3/1] yields 2. Exponent 511 under 2/1 overflows
and cannot fall through to 3/1. Halting requires all guards to fail.
A step bound exhausted without that evidence is inconclusive.

### Signed products

Decode Q in most-significant lane first order as four signed i16 values
(s,u), scalar and three-vector. For y=(t,v) use the Hamilton product
(st−u·v, sv+tu+u×v). Conjugation negates u in widened arithmetic.
Index k is 0..3 in the same order. Each component has magnitude at most
4 times 2^30. There is no implicit repacking, projective identification or
nonzero requirement for ring multiplication. Four minimum components give
self dot 2^32. Its exact square exceeds W and its low word is zero.

### Division, CRT and ticks

Ordinary division requires y>0 and x=qy+r with q≥0 and 0≤r<y.
Positive division requires x,y>0, q≥0 and 1≤r≤y. Apply ordinary division
to x−1 and add one to the remainder. Subtracting one reverses this map,
so both conventions are unique. At (64,8), 63=7×8+7 yields (7,8).
the ordinary result is (8,0). A zero divisor fails both guards.
CRT existence follows from (40x+45y+36z) mod 60 and uniqueness from
pairwise coprimality. Index 60 is not distinguishable from 0 by residues.
For ticks start with (x,y), check (a,b) → (b,a mod b) only when b>0,
decreasing the second coordinate, and stop exactly at b=0. Count the
final transition. For (55,34) the remainders are 21,13,8,5,3,2,1,0.

## Three small derivations

* For plus(0,0), the exact sum is zero. Its only canonical residue in W is
  zero. Claiming 1 with mask 1 passes the XOR equation and fails rule 3.
* For transpose(128), only input 8×0+7 is set. The swapped address
  8×7+0 is 56. Swapping is bijective, so all other bits are clear.
* For step(0,0,1), the heads and digits are legal. Lane zero has e=0,d=1,
  so the miss rule derives 0. The unchanged output alone cannot prove
  a miss. For step(0,0,0) the output is also 0 but hit is 1.

## Two closed finite claims for §38.25

The [book](https://github.com/the-omega-institute/trureturing-books/blob/2a28ce49200e421bbfefea1506c11244b571390f/books/quantum-geometry/zh/ch38-s25-past-goal-intersection-is-now-42.md#L31)
fixes a six-bit domain. Interpret each node producing B pointwise over
all 64 indices. Neither graph may take its expected output as a premise.
Below E(j,t) abbreviates plane(2^j,t×2^j). Intersection, union and No11
use meet, or and no11. The two claims are separate closed derivations.

* A(w) requires even positions zero and odd positions one. Intersect E(j,j mod 2)
  for j=0..5. Necessity fixes w=2+8+32. Conversely this sum has exactly
  those bits, so A(w) iff w=42. High bit on the left gives ?0?0?0 and 1?1?1?.
* B(w) uses w=8q+d with q,d in U3. For j=0..2 take the union of
  plane(9×2^j,2^j) and plane(9×2^j,8×2^j). Intersect the three unions.
  Each pair is opposite, equivalently q+d=7. For d from 0 through 7 the
  survivors are 56,49,42,35,28,21,14,7. Intersecting No11 leaves 21 and
  42. Within this complement set q>d iff q≥4, so intersect with E(5,1).
  Only 42 remains. Conversely 42 has q=5,d=2, no adjacent ones and
  satisfies the strict inequality.

Both outputs must be exactly 2^42, including all 63 negative cases.
Omitting direction leaves two bits. Reversing it leaves 2^21.
Intersecting plane(61,40) with No11 gives 2^40+2^42 and still shifts
to 1 by 42 places. A missing cell, changed reference or constant graph
cannot certify either original program. There is no privileged 42 opcode.

These are predicates on the same raw word under two distinct layouts.
Keeping coordinates p=d and g=q while interleaving pairs sends block
address 56 to 42 and 42 to 38. A change of interpretation does not
establish that permutation. Likewise support does not determine matrix
probabilities. The finite claims make no assertion about physical time.
