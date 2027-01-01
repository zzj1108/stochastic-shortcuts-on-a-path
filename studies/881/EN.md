# A joint bound on nine- and ten-cycles

*Study 881   ·   Two orbit systems inside a flip component*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a Moore graph of degree 57 and diameter two. Let P count Petersen copies in the host. Let A and B count unoriented cycles of lengths nine and ten in the open components of its hexagon flip graph. We prove

```
261(A + B) + 328P ≤ 562,605,534,400
A + B ≤ 2,155,576,760
```

Even if all hexagons have one open colour, at least 40% of the positions counted by state and claw centre must belong to claw permutation orbits of length at least four. If every pentagon has one three-cycle and twenty-six transpositions, the fraction exceeds 63%.

We identify chords of an eighteen-point chart with nine-cycles and follow both orbit systems through nine states. We give sufficient conditions for a positive copy count. Unconditional positivity remains open.

# 02   Why look inside a single colour?

The host has 3,250 vertices and 92,625 edges, with no triangles or quadrangles. Distinct nonadjacent vertices have a unique common neighbour μ. The numbers T of unoriented hexagons and H of pentagons are

```
T = 2,662,660,000       H = 58,094,400
```

Study 880 bounded component size using missing edges. If all hexagons belong to one open component, no edge is missing and every far partner has the same colour. We now count six claws and six pentagons per state, without requiring a second colour.

One can check H using the 56² pentagons per edge. Each edge also has 86,240 far partners. A far pair gives two hexagons, each hexagon having three opposite pairs.

```
5H = 92,625 × 56²       3T = 92,625 × 86,240
```

# 03   States, flips and components

Write c₀ through c₅ around a hexagon. Add the common neighbours a₀, a₁, a₂ of the three opposite pairs, called tips. Read core indices modulo six and tip indices modulo three. The induced nine-set is a state Q.

```
aᵢ = μ(cᵢ,cᵢ₊₃)      bᵢ = μ(aᵢ₊₁,aᵢ₊₂)
```

A flip removes aᵢ and inserts bᵢ. The new tips are cᵢ, cᵢ₊₃ and bᵢ. This operation is reversible, with three neighbours per state. A component is a colour.

Adjacent removed and inserted vertices complete a Petersen graph. The ten vertex deletions of a copy give precisely one closed component. The others are open. Copies are counted by vertex set. These facts are proved in Study 872, Sections 2–4.

First fix any family of whole open components with N states. Only for the global sum do we put N = T − 10P.

# 04   Two kinds of sliding windows

Fix a claw consisting of X and three neighbours. Each neighbour is a branch, with its other 56 neighbours called children. Children in two different branches are perfectly matched by uniqueness of common neighbours with the other branch.

A lap through the three branches gives a permutation. An orbit of length k strings together 3k children. Five consecutive children together with the claw form a state. Sliding one position is a flip. In an open component k is at least three.

On a pentagon each vertex has 55 outside neighbours called labels. Follow the five matchings in star order to obtain another permutation. An orbit of length j strings together 5j labels. Four consecutive labels with the pentagon form a state. A fixed label corresponds to a Petersen copy containing this pentagon.

Study 872, Sections 8–10 identifies open nine- and ten-cycles bijectively with the orbits k = 3 and j = 2 respectively.

# 05   Counting positions

Each core point and its three neighbours give a claw. Each tip and either three-edge arc between its neighbours give a pentagon. There are six of each kind per state.

Mark a centre when its claw orbit has length three. Let M count the marks and U the unmarked positions. Count a pentagon position as long when its orbit has length at least three and let L be their total. Each position includes its state and is counted with multiplicity.

```
M = 9A         U + M = 6N         L + 10B = 6N
```

For example a claw three-cycle contributes one mark in each of nine states. A pentagon three-cycle contributes one long position in each of fifteen states. The same orbit length refers here to two different permutations.

A and B refer to the selected family throughout. Section 1 takes all open components.

# 06   Chords in the eighteen-point chart

Starting from Q, delete aᵢ and then cᵢ₊₃. The two insertions are bᵢ and pᵢ. The third step retains pᵢ and cⱼ and inserts t(i,j). Read b modulo three and p modulo six.

```
pᵢ = μ(cᵢ,bᵢ)       t(i,j) = μ(pᵢ,cⱼ)      j = i ± 2
```

Study 880, Sections 5–7 proves the eighteen points c, a, b, p are distinct. Within the first twelve, pᵢ meets only cᵢ and bᵢ. The only possible extra edges are chords between pᵢ and pᵢ₊₂. Write Dᵢ for their indicators.

If a chord exists, uniqueness forces both third-step heads.

```
Dᵢ = 1  ⇒  t(i,i+2) = pᵢ₊₂    t(i+2,i) = pᵢ
```

# 07   One chord marks one centre

At centre c₁ take branches c₀, c₂ and a₁ in this order. The following nine children follow the branches three times. The only unsettled link is from p₀ to p₂. The last child already meets the first.

```
a₀   c₃   c₄   c₅   a₂   b₀   p₀   p₂   b₂
```

The first five are the current window. Taking two steps from each end uniquely determines the remaining four by matching. Thus the window lies on this claw nine-cycle exactly when D₀ = 1. Rotation gives the mark rule.

```
hᵢ₊₁ = Dᵢ       h₀ + h₂ + h₄ ≤ 2       h₁ + h₃ + h₅ ≤ 2
```

Three chords of one parity would form a triangle. The illustration shows D₀.

# 08   The edge needed for a ten-cycle

Let Hᵢ consist of four successive core points starting at cᵢ together with aᵢ. For H₀ take the star order c₂, c₀, c₃, c₁, a₀.

```
a₂   c₅   c₄   a₁   b₂   p₂   t(2,0)   t(1,3)   p₁   b₁
```

The first four labels are the points outside H₀ in the state. Extend three steps from each end to obtain the listed positions. Closure needs precisely the edge between the two t points. Its presence gives period dividing two, and openness excludes a fixed point.

Write Tᵢ for the event that the Hᵢ position is in a transposition. Rotate the path to get

```
Tᵢ  ⇔  t(i+2,i) ~ t(i+1,i+3)
```

The tilde denotes host adjacency. This test uses the same p points as Section 7, enabling a comparison of the two orbit systems.

# 09   Exclusion at adjacent marks

If h₁ and h₂ are both one then D₀ and D₁ are present. Now T₀ would join p₀ to p₃. These share b₀, so H₀ must be long.

Next put u = t(2,4) and v = t(1,5). By the forced heads of Section 6, T₁ and T₅ require the second adjacency in their respective rows.

```
T₁      u ~ p₂       u ~ p₁
T₅      v ~ p₁       v ~ p₂
```

If both hold then u and v are common neighbours of p₁ and p₂, hence equal. But u meets c₄ and v meets c₅, giving a triangle.

Two adjacent marks therefore force at least two long positions, the middle one and at least one flank.

```
D₀ D₁ = 1   ⇒   ¬T₀   and   ¬(T₁ ∧ T₅)
```

# 10   Three marks in succession

Suppose D₂ is present too. Put u = t(3,5) and v = t(1,5). If T₂ and T₅ both hold then u and v meet p₂ and c₅. Hence u = v, yet they meet p₃ and p₁ respectively, joined by D₁. This gives another triangle.

Write gᵢ for a long position with middle edge cᵢ cᵢ₊₁, so Hᵢ₋₁ is outside a transposition. The conditions read

```
hᵢ hᵢ₊₁ = 1       ⇒   gᵢ = 1,   gᵢ₋₁ + gᵢ₊₁ ≥ 1
hᵢ hᵢ₊₁ hᵢ₊₂ = 1  ⇒   gᵢ₋₁ + gᵢ₊₂ ≥ 1
```

Up to rotation and reflection the minimum f of the number of long positions under these tests is as follows. No global attainability is asserted.

```
h    000000  000001  000011  000101  000111
f       0       0       2       0       3
h    001001  001011  001111  011011
f       0       2       3       4
```

# 11   Two words along a nine-cycle

Fix a claw three-cycle. Let X be its centre, A₀ to A₂ its branches, and v₀ to v₈ its cyclic children, with vᵢ meeting Aᵢ. Branch indices are modulo three, child indices modulo nine. State Qᵢ uses children vᵢ through vᵢ₊₄.

Whenever vⱼ is internal its claw uses the preceding and following child and its branch. The orbit also needs a matched child edge. A flip retaining a core centre with its claw slides along that claw track, so its mark sⱼ is constant during these windows.

In Qᵢ₋₁ and Qᵢ the branch Aᵢ has neighbours X, vᵢ and vᵢ₊₃. Denote its mark by tᵢ. A single-index t is a bit, distinct from the two-argument point of Section 8.

```
core    X   Aᵢ   vᵢ₊₃   vᵢ₊₂   vᵢ₊₁   Aᵢ₊₁
marks   1   tᵢ   sᵢ₊₃   sᵢ₊₂   sᵢ₊₁   tᵢ₊₁
```

# 12   The loss from odd length

Apply Section 7 to the two alternating triples in Section 11. The first contains the marked X, so both child marks cannot be one. The other relates the branch and child marks.

```
sᵢ₊₁ sᵢ₊₃ = 0        tᵢ sᵢ₊₂ tᵢ₊₁ = 0
```

Stepping by two traverses a single cycle of length nine. Consecutive positions cannot both be chosen, leaving at most four marks.

```
0   2   4   6   8   1   3   5   7   0
```

To return to states, let m count marks in one state and b count unordered pairs of marks two core steps apart. Each alternating triple holds zero, one or two marks, giving b ≥ m−2.

With the first mark at the fixed centre, the nine readings count 2Σs ordered pairs, at most eight. Every mark is a centre in exactly one such count.

```
2(M−2N) ≤ 2Σ b ≤ 8A = 8M/9      ⇒      5M ≤ 18N
```

# 13   A run of four branch marks is impossible

Let Uᵢ be the common neighbour of vᵢ and vᵢ₊₄, and Yᵢ that of Uᵢ and X. These are local vertices, distinct in notation from the total U.

```
Uᵢ = μ(vᵢ,vᵢ₊₄)        Yᵢ = μ(X,Uᵢ)
```

In the core order of Section 11 the three tips are Aᵢ₊₂, vᵢ and vᵢ₊₄. Hence b₀ is Uᵢ and b₂ is vᵢ₋₁ in Section 6. Thus p₀ is Yᵢ and p₂ is Uᵢ₋₁. A branch mark tᵢ joins these two points.

```
tᵢ = 1   ⇒   Yᵢ = Yᵢ₋₁
```

After a rotation four consecutive marks would identify Y₀ through Y₄. Then U₀ and U₄ share Y₀ and v₄. The neighbours differ since only Y₀ meets X. Thus U₀ equals U₄, impossible because v₀ and v₈ are adjacent.

# 14   Three integers at each marked position

At each marked position start the six-bit word at that core point. Take the lexicographically smaller of the two orientations. Assign the three integers below. Unmarked positions contribute nothing.

```
word        α      β      γ
100000    −12     −8     −8
100001    −16    −12     −8
100010      0      0      1
100011     −3      0      1
100100      0      0     −8
100101      0     −4     −8
100110      1     −2      1
100111      5      0      1
101001     −4      0      1
101101      0      1      1
110001    −13    −10     −8
110011      0      4      1
```

Finite linear optimization suggested the first two columns. The proof uses only the integer tests below. The third column is nine times the count of marked distance-two partners minus eight, reproducing Section 12.

# 15   Lower bounds from the states

Sum Section 14 over all m marks in a state, writing α, β, γ for the sums. Use f from Section 10. No compatibility assumption between rows is required.

```
state     f      α      β      γ
000000    0      0      0      0
000001    0    −12     −8     −8
000011    2    −32    −24    −16
000101    0      0      0      2
000111    3    −19    −10     −6
001001    0      0      0    −16
001011    2     −3     −6     −6
001111    3     10      8      4
011011    4      0      4      4
```

Write l for the actual number of long positions in a state. Using l ≥ f, one checks each row directly.

```
α ≥ 29m − 58 − 16l        β ≥ 18m − 52 − 4l
γ ≥ 10m − 36
```

# 16   Upper bounds from the nine-cycles

Each mark is read once as the centre of its claw nine-cycle. Use the order of Section 11 with Section 14. We need all three column totals to be nonpositive on every permitted nine-step circuit.

Let r be the length of the run of ones ending at tᵢ. By Section 13 it is at most three and we may start where tᵢ is zero. Two bits a, b and the counter r encode 16 nodes. Choose new bits x, y.

```
(a,b) = (sᵢ₊₁,sᵢ₊₂)      (x,y) = (sᵢ₊₃,tᵢ₊₁)
node = 8a + 4b + r        choice = 2x + y
```

A step is allowed under the following three tests. They determine the next node and the word to read at this step.

```
ax = 0         bry = 0         r + y ≤ 3
next = 8b + 4x + (r+1)y
word = (1, [r>0], x, b, a, y)
```

After nine steps the walk returns to its starting node, one of 0, 4, 8, 12.

# 17   An integer certificate

For each allowed start z initialize layer zero at z with three zeros. At other nodes use −300 in every coordinate. For a permitted step from i to j of vector cost c, form each coordinate of the next layer at j as the maximum of the following candidates.

```
−300       F(k,i) + c(i,j)    for each allowed step i → j
```

The coordinates are maximized separately. One path need not realize all maxima. The finite floor −300 merely supplies values at empty entries. The proof uses only the step inequalities and the boundary values.

```
F(k,i) + c(i,j) ≤ F(k+1,j)
F(0,z) = (0,0,0)       F(9,z) = (0,0,0)
```

Track.bound in the Lean file gives ten layers. Track.step checks every allowed step and Track.telescope inducts on path length. Every nine-step return therefore has nonpositive total in each coordinate.

# 18   Joint orbit inequalities

Summing Section 15 over states and Section 17 over nine-cycles uses exactly the same marked positions. Each occurrence is specified by its state and distinguished centre.

```
29M ≤ 58N + 16L       9M ≤ 26N + 2L
5M ≤ 18N
```

Substituting M = 9A and L = 6N − 10B gives three constraints for every open family.

```
261A + 160B ≤ 154N
81A + 20B ≤ 38N
5A ≤ 2N
```

The first is useful when ten-cycles are numerous. If every pentagon position in the family is in a transposition then L is zero, giving M ≤ 2N. At most one third of claw positions are marked. The third bound always limits the proportion to three fifths.

# 19   Odd size and overlapping copies

Now take all open components. For each pentagon write f for the number of fixed labels, b for the number of transpositions and r for the labels lying in orbits of length at least three. Here f is a local fixed-point count.

```
f + 2b + r = 55         r = 0  or  r ≥ 3
r + 3f ≥ 3
```

Without a fixed point oddness forces r at least three. Each copy contains twelve pentagons. Each fixed label specifies a copy on that pentagon. Conversely, the unique outside neighbour in the copy at the chosen starting vertex recovers the label. Even for shared pentagons we have

```
Σ f = 12P       Σ b = B       5Σ r = L
L + 180P ≥ 15H = 871,416,000
```

Fixed labels give only closed windows and contribute nothing to L.

# 20   The global sum

Let D be the nonnegative slack of the first cycle inequality of Section 18, and E the nonnegative slack from Section 19. Substitute N = T − 10P.

```
D = 154N − 261A − 160B = 58N + 16L − 29M
E = L + 180P − 871,416,000
```

Add back 101B and use 10B = 6N − L.

```
261(A+B) = 154N + 101B − D
2610(A+B) + 3280P + 10D + 101E
    = 2146T − 101 × 871,416,000
    = 5,626,055,344,000
```

Dropping the nonnegative slack terms, dividing by ten and rounding down gives

```
261(A+B) + 328P ≤ 562,605,534,400
A+B ≤ 2,155,576,760
```

These are cycles in the open part of the flip graph. Host cycles of those lengths are different objects.

# 21   Necessary conditions at the integer cap

The remainder on division by 261 is 40. Attaining the integer cap gives 328P + D + 101E/10 = 40, forcing P = 0. Then L = 6T − 10B is divisible by ten, as is E, so E vanishes.

Every pentagon has r at least three with mean three, forcing equality individually. Each has one three-cycle and twenty-six transpositions.

```
L = 871,416,000       B = 1,510,454,400
A = 645,122,360       D = 40
```

Locally the minimum slack of the α inequality in Section 15 is 58 for no mark, 17 for one mark and 6 for type 011011. Each long position above f adds 16. Their sum is at most D since the nine-cycle score is nonpositive.

Thus there is no unmarked state, at most two singly marked states and at most six states of type 011011.

# 22   Tests for Petersen copies

Compute U from claw orbits of length at least four, counting 3k for each of length k. Compute L from pentagon orbits of length at least three, counting 5j for each of length j. Neither statistic requires first decomposing the flip graph.

Substitute M = 6N − U in Section 18. All three inequalities give lower bounds on P.

```
120P ≥ 12T − 5U
1160P ≥ 116T − 29U − 16L
280P ≥ 28T − 9U − 2L
```

Take the maximum of zero and the three rounded-up quotients. Any strictly positive numerator forces a copy. The first test alone gives

```
U < 6,390,384,000   ⇒   P ≥ 1
```

The upper bound in Section 20 has the opposite direction for P and cannot by itself prove positivity.

# 23   The full-support one-colour case

If all hexagons belong to a single open component then P = 0 and N = T. Sections 18 and 22 force

```
A ≤ 1,065,064,000        U ≥ 6,390,384,000
U / (6T) ≥ 2/5
```

If each pentagon also has just three labels outside transpositions, L takes its minimum. Even without equality in the combined cycle bound this gives

```
261A ≤ 58T + 16 × 871,416,000
A ≤ 645,122,360        U ≥ 10,169,858,760
U / (6T) > 0.63
```

The case survives. For example at the level of these counts alone take A = B = 0 and U = L = 6T. All three lower bounds are nonpositive. This numerical check supplies no graph. A further question is how many positions the longer claw orbits can simultaneously carry.

# 24   Formal scope and independent checks

Geometry in Lean 4.19.0 proves local exclusions from incidences and distinctness. State checks six-bit mark and length constraints. Track verifies the integer potentials and sums around nine-step walks. Ledger derives joint bounds, equality restrictions and copy tests from state, track and pentagon records.

Construction of these records from the graph, orbit correspondences, equality of the two sums and the inputs of Studies 872 and 880 remain paper arguments. This is a partial formalization.

An independent enumeration tests 262,144 pairs of nine-bit words. The 18,565 admissible pairs give maximum zero in each column. Additional tests try 3,136 closures on 49 local charts and check twelve pentagons in Petersen. No completion of the local graphs is assumed.
