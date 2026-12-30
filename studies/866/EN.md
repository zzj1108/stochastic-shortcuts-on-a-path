# Three pairings at a claw and Petersen copies

*Five local tests and a threshold of 4,425 pairs*

Zijia Zhang  ·  2026-12-31  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a simple strongly regular graph with parameters (3250,57,0,1). Let P count Petersen copies by vertex set. Fix a centre x and three neighbours. Use three readings of this claw, retaining any subset of the paired occurrences in each. Write S for their combined count.

```
S ≥ 4425    ⇒    P ≥ 1.
```

Without a transposition the separate bounds add to 3×1484=4452. Joint counting reduces this to 4424. The proof uses triples and a permutation at one claw, with no bound on the earlier excess W.

## A more local test

Sufficient pairing at five specified positions forces a transposition. If the initial label is outside a transposition, the proof locates a swap on a different orbit.

It remains open whether a host must contain a claw passing either test.

# 1  Notation and three branches

Let i,u,v be distinct neighbours of x. Adjacent vertices have no common neighbour. Distinct nonadjacent vertices have a unique common neighbour μ. Thus triangles and quadrangles are absent. Start with labels on the i branch.

```
T = N(i) ∖ {x},                 card(T)=56.
C_z=z,       B_z=μ(u,z),       A_z=μ(v,z),       z∈T.
```

The branches are the neighbourhoods of i,u,v with x removed. They are disjoint. Each point has exactly one neighbour on each other branch. Indeed it misses the other parent, and their common neighbour is the desired point.

```
A_a ∼ C_a,      B_b ∼ C_b,      A_a ∼ B_s(a),      j=s⁻¹.
```

The last matching defines a permutation s on 56 labels. A fixed point would give a triangle on the three points of that label. Exchanging u and v replaces s by j.

We use H,V,L for three types of position on the same label set. The Lean source calls the third type W.

# 2  How a swap gives a copy

When s(z)=t and s(t)=z, take root i with neighbours x,z,t. Attach the child pairs (u,v), (B_z,A_z) and (B_t,A_t), respectively. The children give this hexagon.

```
u  —  B_z  —  A_t  —  v  —  A_z  —  B_t  —  u.
```

Disjoint branches and injective matchings give ten distinct vertices. Opposite children have the same parent. These fifteen edges form a Petersen graph. Every nonedge has a common neighbour within it, so no additional edge can occur.

Different swaps are recovered from the neighbours of i in the copy. Conversely, deleting i and its three neighbours in a copy through the claw leaves a hexagon that gives a swap. Denote the count by c.

```
0 ≤ c ≤ 28,              P ≥ c.
```

# 3  A common table for three readings

Write E(a,b,c) when some d meets A_a, B_b and C_c. Here c is a row label. Each two coordinates determine the third. The three projections satisfy

```
∃c E(a,b,c)   ⇔   a≠b,   s(a)≠b.
∃b E(a,b,c)   ⇔   a≠c,   s(a)≠c.
∃a E(a,b,c)   ⇔   b≠c,   s(c)≠b.                           (1)
```

For example, given a,b the vertices are adjacent when b=s(a). When b=a their common neighbour is C_a, which has no neighbour in its own branch. Otherwise their unique common neighbour d is outside the three branches and cannot be any of their parents or x.

Thus d meets exactly one C_c, given by μ(i,d). Relabelling the branches proves the other two assertions. The table has 56×54=3024 triples.

# 4  Which triples pair

Fix a and read E(a,b,c) as b→c in the auxiliary permutation π_a. By (1) this is a derangement after omitting a and s(a). An H pair consists of opposite arrows with the same source a.

```
E(a,b,c)  ↔  E(a,c,b)       H
```

The double arrow denotes a proposed partner. Both triples must occur to make a pair. By Study 865, Section 4 this means the same crossed flag edge appears at anchors b,c. Count the unordered pair once.

The reversed reading exchanges A and B. Moving the root to u and using B labels instead changes a triple to (c,s(a),b). The three partner maps are therefore

```
H    (a,b,c) ↦ (a,c,b)             {b,c}
V    (a,b,c) ↦ (c,b,a)             {a,c}
L    (a,b,c) ↦ (j(b),s(a),c)       {s(a),b}.
```

The last column gives the corresponding anchor pair. Use each reading once.

# 5  Why there are three readings

For an ordered triple (i,u,v), keep the third branch fixed and compare the other two through their matching. Interchanging the first two reverses the two coordinates being swapped. Thus the six orders give three full pair sets, each twice.

Let ρ denote cyclic rerooting. Substitution into (1) preserves all the projections with the same permutation s.

```
ρ(a,b,c) = (c,s(a),b).
ρ²(a,b,c) = (b,s(c),s(a)).
ρ³(a,b,c) = (s(a),s(b),s(c)).
```

Reading H pairs on the original, once-rotated and twice-rotated tables gives H,L,V. In the last case both anchor labels are transported by s.

For 9-core records select any valid subset in each reading, for example pairs surviving at both ends. If the two orders representing a reading retain different subsets, merge them by set union with duplicates removed.

# 6  Testing a position for gaps

For H the reverse of b→c is absent from the whole table exactly when c=s(b). A reverse arrow that exists can still come from a different source. The other two conditions follow from (1) as well.

```
H      b→c             c=s(b)
V      a→c             a=s(c)
L      s(a)→b          b=s²(a)
```

A position is clean when every incident arrow whose reverse exists has that reverse at the same source. Write H(z), V(z) and L(z) for cleanliness. The arrows in the last column are exempt.

With no transpositions, z, s(z) and j(z) are all unavailable as partners at z. Each of the other 53 labels has both directions. Therefore every position has degree at most 53, with equality exactly when clean.

Seeing 53 pairs suffices to use this property in a proof by contradiction.

# 7  Propagation at an omitted reverse

Use integer shorthand along the orbit of z. Write 0=z, 1=s(z), −1=j(z), and in general r for the r-th iterate at z. Use k for another label and sk for s(k). Different integers can denote the same point.

If E(k,0,1), then H(1) forces E(k,1,2). The arrow from 1 at source k cannot return to 0. Any endpoint other than 2 would require a reverse at k by cleanliness, contradicting the unique arrow entering 1. Backward propagation works the same way.

```
E(k,0,1)   + H(0)    ⇒   E(k,−1,0)
E(1,k,0)   + V(0)    ⇒   E(0,k,−1)
E(1,k,0)   + V(1)    ⇒   E(2,k,1)
E(a,s²(a),c) + L(s(a))   ⇒   E(j(a),s(a),c).
```

The last line takes one step backwards in the L reading. Each use requires cleanliness at the indicated position.

# 8  The first four positions

Suppose z itself is outside a transposition. By (1) there is a unique k with E(k,0,1). Assume H(0), V(0), H(1), V(1). First propagate in both directions using H.

```
E(k,−1,0),      E(k,0,1),      E(k,1,2).
```

These triples exclude −1, 0, 1 and 2 as values of k. Apply V to the first and second triples, then H(0) to the second result. This yields

```
E(0,−1,k),      E(1,0,k),      E(1,k,0).
```

Use V to propagate in both directions from the last triple. Apply H(1) to the resulting E(2,k,1).

```
E(0,k,−1),      E(2,k,1),      E(2,1,k).                       (2)
```

Only the two directions at two labels have been used. The third reading will now test the labels in (2) against the twisted partner rule.

# 9  The fifth position fixes the orbit

Theorem 1. If the following five positions are clean, s has a transposition. If z is outside a transposition, z is on a four-cycle and the k of Section 8 is on a transposition.

```
H(0),   V(0),   H(1),   V(1),   L(−1).
```

The figure shows the two forced orbits. Continue from Section 8. First exclude the three-cycle case 2=−1. Applying L(−1) to E(k,−1,0) gives E(1,sk,0), since s²(k)=−1 would imply k=0. Comparison with E(1,k,0) gives sk=k, a contradiction.

Now 2 differs from −1, so we may apply L to E(0,−1,k).

```
E(−2,1,k),       E(2,1,k)      ⇒      −2=2.
```

Two coordinates determine the third, so s⁴(z)=z. With fixed points and transpositions excluded at z, this orbit has length four.

# 10  Locating the swap on another orbit

Now 3=−1 and 4=0. Apply L(−1) to E(k,−1,0). Since k differs from 1, s²(k) differs from −1. Then use H(0), with k distinct from 2 ensuring the swap is allowed.

```
E(2,sk,0)   ⇒   E(2,0,sk).
```

The last triple gives an L arrow without a reverse. Propagate backwards at L(−1) by the last rule of Section 7 to obtain

```
E(1,−1,sk).
```

On the other hand L(−1) applied to E(2,k,1) gives E(jk,−1,1). Apply V(1), since jk=2 would imply k=−1.

```
E(1,−1,jk)     ⇒     sk=jk     ⇒     s²(k)=k.
```

This identifies the swap {k,sk} and proves Theorem 1. For selected records, at least 53 pairs at each of these positions suffice to force some swap. Assuming no swap would make all five positions clean.

# 11  Ordering the positions

Assume from now on that s has no transpositions. On each orbit of length d, cyclically order 3d positions as follows. Mark a gap by 1 and a clean position by 0.

```
H(z) → V(z) → L(s z) → H(s z) → V(s z) → L(s² z) → …
```

Let b_i be the mark i steps from any starting position, numbered from zero. Theorem 1 forbids simultaneous zeros at five specified locations in a nine-position window.

```
b₀ + b₄ + b₅ + b₇ + b₈ ≥ 1.                                  (3)
```

Starting at L(−1) gives exactly the positions of Theorem 1. For starts of type H or V, rotate the root. The new H(y), V(y), L(s y) correspond respectively to the old L(y), H(y), V(y). Thus every start satisfies the inequality. The figure marks the positions used by each test.

# 12  Two restrictions outside four-cycles

For an orbit with d different from four we have two further inequalities.

```
b₀ + b₁ + b₂ + b₃ + b₄ ≥ 1.                                  (4)
b₀ + b₁ + b₅ + b₆ + b₇ ≥ 1.                                  (5)
```

For (4), start at H(0). With no gaps the argument of Section 8 applies. Now use L(1). If 2=−1, swapping E(k,1,2) gives E(0,sk,2), contradicting E(0,k,−1). Otherwise swap E(0,−1,k) to get −2=2 again, contrary to d differing from four.

For (5), start at L(1). The positions are

```
L(1),    H(1),    V(2),    L(3),    H(3).
```

Suppose all five are clean. Starting with E(k,0,1), use H(1) to obtain E(k,1,2). If k=3 then V(2) propagation gives E(2,1,1), impossible. Thus k differs from 3.

# 13  Using the separated positions

Apply V(2) and L(1) separately to E(k,1,2). The latter is permitted because s²(k)=1 would give sk=0, contradicting E(k,0,1).

```
E(2,1,k),       E(0,sk,2).
```

If 3=0, the second triple continues at V(2) to E(2,sk,1). Applying H(1) to the first gives E(2,k,1), forcing sk=k.

If 3 differs from 0, swap the second triple using V(2), then L(3). The latter is justified by k differing from 3.

```
E(2,sk,0)   ⇒   E(k,3,0).
```

As 4 differs from 0, H(3) gives E(k,0,3). Comparing with the initial E(k,0,1) yields 3=1, violating the assumption of no transpositions. Changes of starting type follow Section 11. This proves (5).

# 14  Twelve positions on a four-cycle

We will show that at least a third of the positions on each orbit have gaps. A four-cycle gives a circular word of length twelve. Here we use only (3).

Four-cycle part of Theorem 2. A word satisfying all twelve translates of (3) contains at least four ones. Exhaust the 4096 binary words, with position 0 least significant. Let m be the integer encoding the word.

```
M = 2⁰ + 2⁴ + 2⁵ + 2⁷ + 2⁸ = 433.
y = (1 + 2¹²)m.
```

Shift y right by each of 0 through 11 bits and take the bitwise intersection with M. Require a nonzero result every time. Exactly 3137 words pass and the minimum number of ones is four.

Lean proves the lower bound directly for twelve Booleans. The independent program uses the bit test above. The minimum concerns the word test alone.

# 15  A finite check for the other orbits

For orbits of length d different from four, encode nine positions as m, again with the first bit least significant. Write a,b for the first and last eight bits. Use only windows satisfying (3)–(5).

```
a = m mod 256,          b = ⌊m/2⌋,          ε = m mod 2.
M₁ = 433,            M₂ = 31,            M₃ = 227.
```

Require a nonzero bitwise intersection with each mask. Of 512 windows, 471 survive. Below are 256 potential values in order of a from 0 through 255, one digit per value.

```
44444222422020204231201030102010
43334222301020104110201030102010
43313111321020104110201030102010
42202010301020104110201030102010
43414121422020204231201030102010
42202010301020104110201030102010
43313111321020104110201030102010
42202010301020104110201030102010
```

Substitution into every surviving window verifies

```
1 + Φ(b) ≤ 3ε + Φ(a).                                         (6)
```

Sum around the orbit. The last eight positions are the first eight of the next window, so all potential values cancel. At least d of the 3d positions have gaps. This and Section 14 prove Theorem 2.

# 16  Counting at one claw

Theorem 3. Write h,v,l for the three full pair counts and S for the sum of the selected counts. With no transposition at this claw,

```
S ≤ h+v+l ≤ 4424.                                              (7)
```

There are 168 positions. Section 6 bounds each degree by 53, with a loss of at least one at each gap. By Theorem 2 there are at least 56 gaps. Each pair is counted at its two ends, giving

```
2(h+v+l) ≤ 168×53 − 56 = 8848.
S ≥ 4425    ⇒    c ≥ 1    ⇒    P ≥ 1.
```

When two readings already have 1484 pairs each, the third can have at most 1456 in the absence of a transposition. Finding a 1457th pair suffices.

## An alternative accounting

Lean uses the potential 3Σ i b_i on four-cycles for i from 0 through 11. Its increment is 36b₀−3Σ b_i. Elsewhere it uses 12Φ. Both satisfy the same step inequality.

# 17  Two directions can both reach 1,484

Keep only (1) and uniqueness of each completion. Split labels 0 through 55 into fourteen consecutive groups of four. Let s cycle forward in each group. Let k(z) be the first point of the next group, wrapping at the end.

For each z put t=s(z) and r=k(z). Include three ordered triples.

```
(t,z,r),       (r,z,t),       (t,r,z).
```

Remove the 56 cycle edges {z,t} and the 56 edges {z,r} from the complete graph. Split the remaining 1428 edges into 476 triangles and include all six orders of each. The checker supplies 68 initial triangles, translates each by 8i modulo 56 for i from 0 to 6 and verifies the edge partition.

In the first two coordinates each cycle edge contributes only the reverse direction and each edge to r contributes both. The other projections follow by the same check.

```
h=1484,      v=1484,      l=35,      c=0.
```

# 18  Finding a swap at a lower total

The second abstract model has 3310 pairs. For the first sixteen labels use the supplied triple table with permutation

```
(0 1 2 3) (4 5) (6 7) (8 9 10 11) (12 13 14 15).
```

Write the other labels as D(p,a,y)=16+20p+4a+y, with p in {0,1}, a modulo five and y modulo four. Increment y for the permutation. For each fixed a use the same eight-point table.

At fixed p and distinct a,b put c=3(a+b) modulo five. Include the first line. For d from 0 to 3 include every order of the second line. Vary a over five values and x,y modulo four.

```
(D(p,a,x), D(p,b,y), D(p,c,−x−y))
(4d+x, D(0,a,y), D(1,a+d+1,−x−y)).
```

The checker verifies all projections and the five tests at 0. The triple E(4,0,1) identifies k=4, so Theorem 1 locates the swap {4,5}.

```
h=1058,      v=1023,      l=1229,      c=2.
```

Neither model is asserted to arise from the host or its 9-cores.

# 19  What global positivity still needs

Give an unordered claw A a contribution of one if either the five-position test succeeds or S≥4425. Let M count distinct such claws. A Petersen copy contributes ten claws, one at each possible centre. Hence

```
Σ_A c(A) = 10P,                P ≥ ⌈M/10⌉.
```

A claw passing both tests still counts once. A proof of M≥1 is missing. Concentration in one reading does not guarantee enough pairs in the third.

## The scale of the gap

By Study 865, equation (7), if P=0 the 55 choices of v at fixed i,x,u have 1540 full pairs in total, an average of 28 per ordered flag. The mean combined full count per claw is 84.

This is far below 4425. Averaging alone cannot guarantee the threshold. One next question is how the five local positions can receive enough pairs from vertices shared with neighbouring claws.

# 20  Verification and references

P866.lean constructs (1) from host adjacency axioms. Given a complete duplicate-free roster of 56 labels, Flag.main proves that total full incidence above 8848 gives ten distinct vertices and the fifteen Petersen edges.

Table.locate proves the swap on another orbit. Flag.fivePositions and Flag.fiveDegrees give host conclusions from cleanliness and local degrees. Lean also checks cyclic relabelling of the table, both finite certificates, summation and the degree loss at gaps.

The chart interpretation, monotonicity for selected records and global claw multiplicity are argued in the text. Independent code checks both abstract models and rebuilds the three roots and reversal on the Petersen and Hoffman–Singleton graphs. Both small hosts have no full records.

## Repository reference

Study 865, Labelled obstructions on residual row graphs, Sections 2–6 and 19–21.

```
studies/865/ZH.md       studies/865/EN.md
Git   229ca0325015ac901217251a206907d6888f86d5
```
