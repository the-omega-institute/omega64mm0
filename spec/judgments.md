# Program obligations for Omega64

The [MM0 kernel](GENESIS_CONTRACT.md) checks a fixed theory and a proof.
This document identifies the acceptance requirements that the producer and
receiver must establish independently. The [catalog](catalog.json) lists
all 33 operations and the book revision. Every obligation remains open until
its production binding and proof evidence have been checked.
The [original requirements](https://github.com/the-omega-institute/omega64mm0/blob/beb259655fe3ecd7259184fc938723ee43d8bd7c/spec/judgments.md)
fix the semantic coverage, rejection cases and resource limits for migration.
No consumer should depend on a previous executable or proof format.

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

The caller must bound each original program and observation file at 524288 bytes and check UTF-8. LF ends a physical line. The final LF is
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


The caller must account for all bytes, exact references, operand positions,
row order, guards and the selected business observations. It must bind those
facts to the target, all segments and the Rust result. Preserve the first
failure and its reason. Every successful ordinary MM0 conversion remains
conditional on its declared premise.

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

## What each accepted pair must establish

The caller fixes the graph and required observations independently. The
compiler emits two declarations per row in graph order, `witness` then
`sound`. Both use the [same explicit premise](GENESIS_CONTRACT.md#definition-unfolding).
The receiver must bind the same source, both complete bodies, proof bytes
and generated Rust to one request. These requirements apply to the
126-definition program profile. An extension of the pure MM0 language
does not extend the caller's rule set.

For each row, bind its ordinal, original operation and three tagged slots
before resolving references. Preserve the layout of the referenced values.
Reject invalid domains before accepting a result. For each output position
i from 0 through 63, derive the local inputs from the specified source
positions or earlier checked steps. Check even the inputs whose output is
masked. Check the selected definition, argument order and the unique
allowed selection in both bodies. The final output must agree at every
position, including zeros. An equal numeric result cannot justify a change
of operand, view, route or proof obligation.

### Direct columns and routing

In the table, a mask or permutation specifies wiring the receiver must
derive independently. `meet`, `union` and `xor` are the [MM0 truth
tables](GENESIS_CONTRACT.md#bitwise-requests). A sum witness checks the
result bit. Its `add` or `sub` companion checks that bit and the outgoing
carry or borrow. Start with zero, connect each outgoing flag to the next
column, and retain the final flag even for a modular result.

| IDs | MM0 expansion at each column | Required source binding |
|---|---|---|
| 1, 2 | meet with the diagonal or its complement | Bit i of x and the test i/8 = i%8 or its negation, using integer division |
| 3 | Current pair meets a routed bit with one | Source bit 8(i mod 8) + floor(i/8) of x for every i. Check the permutation independently |
| 5 | xor of the retained and moved bits with the inserted bits | Keep head bits of x, route bits 0..53 up six positions, ignore 54..59, route y into 0..5 and flip bit 63 |
| 15 | meet of two address matches | Compare address i to y under x separately with masks 7 and 56. Require y to be a subset of x |
| 16 | xor of the duplicated x with shifted y | Route x to both three-bit fields and y to the upper field, zero elsewhere |
| 18 | xor of x with the high three bits moved down | Require a six-bit x. Keep the original high bits |
| 19 | meet of two tests for no adjacent pair | For each address i test zero in i AND (i shifted left one) under masks 14 and 48. Mask 14 includes the pair across positions 2 and 3 |
| 20 | meet with the high half of each six-bit slot | Route bits 6j+3..6j+5 for j from 0 through 9. Clear the head |
| 21, 25, 26, 27 | meet, meet, union, xor respectively | Use bit i of both original inputs. Keep board intersection distinct from word AND |
| 22, 24, 32 | sum with add, sub, sub respectively | Use (x,y), (x,y), (0,x) respectively. For neg the source still has x in its first slot |
| 28, 29 | meet of a rotated bit and a keep bit | Check distance d=y below 64 before narrowing. Apply the two routes below |

For a left shift, use bit (i+64-d) mod 64 of x and keep it exactly when
i is at least d. For a right shift, use bit (i+d) mod 64 of x and keep it
exactly when i+d is below 64. At distance zero both routes preserve every
bit. At 64 the request fails. For `shl 1 1 0`, a valid pair for
`and 1 1 0` can have the expected shift names. It converts under the
common premise and gives 1. The original request must reject its wiring
at row 0. Only the correctly routed pair gives 2.

The direct transpose definitions `transpose0` through `transpose63`
select among 64 arguments each. The current routed pair does not invoke
them. With input 128 the receiver must trace output bit 56 to input bit
7. Meeting an arbitrary supplied bit with one gives no evidence for that
index. Likewise the two constituent predicates for 15 and 19 require
proofs of the masks and their coverage. A conversion alone establishes
none of these routing facts.

### Repeated uses of local tables

For the following rows, a table entry may represent many visits. Rebuild
the ordered visits from the original operands. Require a checked
application at each visit, including its argument order, and require
every occupied entry to be visited. Empty positions cannot supply a
lookup. The set of entries alone does not specify their order, their
multiplicity or the original inputs. Check the final witness against this
same path. See the [word constructions](GENESIS_CONTRACT.md) for the
column equations and active fields.

| IDs | Checked local operations | Required ordered visits and guards |
|---|---|---|
| 4, 17 | add and final sum | Accumulate from zero, visiting bits 0..63 for count or 3..5 of a valid six-bit input for shell. Each final carry is zero |
| 6 | union and sub | Start at 30 and subtract one per nonempty pair in positions 0..59. Ignore the four head bits |
| 7, 8 | sub, add and the hit indicator | Bind all six format and miss checks before taking the hit path. Check overflow on all hit lanes for either operation. The miss and hit paths have 27 and 39 words respectively |
| 9, 10, 33 | signed product steps and accumulation | Bind four widened signed products and their signs in the 132-word path. Dot uses component zero with left conjugation. Spin uses left conjugation and mulq uses the original left operand. Keep the chosen component and operand order |
| 11, 12, 30, 31 | nonzero test, trial subtractions and adjustments | Connect each of the 64 quotient decisions and remainder prefixes. Use x for ordinary division. For positive division require x positive, start at x minus one and restore one to the remainder. Require y positive in both modes |
| 13 | four range subtractions and ten additions | Bind all three residues and the result below 60. Check each borrow and carry along the 14-word path |
| 14 | nonzero test, trial subtractions and increments | Bind every Euclidean pair and remainder through the first zero, including the final count. At most 92 rounds for positive y |
| 23 | meet selecting an add branch, and sum | Derive all 2,080 active cells and 2,144 active flag positions from the factors and earlier columns. Slots 1, 3, 9 and 11 stay empty. The unread part of a subtotal is unconstrained |

A valid `plus 42 0 0` pair with multiplication names fails the required
visits for `times 6 7 0`. Removing a used slot also fails even if the
board still converts. Substituting a literal zero for a prior reference
that evaluates to zero fails the source binding even if the MMB is
unchanged. A proof that acceptance implies these properties leaves a
separate obligation to produce an accepted pair within budget for every
valid request.

## Three small derivations

* For plus(0,0), the exact sum is zero. Its only canonical residue in W is
  zero. Claiming 1 with mask 1 passes the XOR equation and fails the exact sum relation.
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
use meet, or and no11. Each claim needs its own closed derivation at the program layer.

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
