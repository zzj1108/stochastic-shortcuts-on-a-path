# Upper bounds for long claw orbits

*Study 882   ·   Adjacent claws and a remainder on fifteen windows*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a Moore graph of degree 57 and diameter two. Let P count Petersen copies and N count open hexagon states. Each state has six claw centres. U and V count positions of period at least four and five respectively. L counts pentagon positions of period at least three.

We give upper bounds for U in terms of other incidence counts. Even within a single open component we obtain the inequality below. O sums the remainders modulo four of the window counts on individual claw orbits of period at least five.

```
8N + O ≤ 8L + 5V
```

If P vanishes and every pentagon has one three-cycle and 26 transpositions, V is at least 2,865,990,400. If claw periods then never exceed five, at least 199,027,112 five-cycle orbits are needed. Unconditional positivity of P remains open.

# 02   From the host to open states

The host has 3,250 vertices, 92,625 edges, no triangles or quadrangles, and a unique common neighbour μ for distinct nonadjacent vertices. To a hexagon with core c₀ through c₅ add the three common neighbours of opposite pairs to form Q. Read core indices modulo six and tip indices modulo three.

```
aᵢ = μ(cᵢ,cᵢ₊₃)       bᵢ = μ(aᵢ₊₁,aᵢ₊₂)
```

A flip replaces tip aᵢ by bᵢ. The corresponding opposite pair and bᵢ become tips. Study 872, Sections 2–4, shows that the ten deletions of a Petersen copy form a closed component. The remaining components are open. Copies are counted by vertex set.

Write T and H for the counts of unoriented hexagons and pentagons. Each edge has 86,240 far partners and lies on 56² pentagons. Each far pair gives two hexagons, with three pairs per hexagon.

```
T = 2,662,660,000        H = 58,094,400
```

Choose any union of whole open components with N states. For the global application N = T − 10P.

# 03   Two permutations, six positions each

Fix a claw with centre X and three neighbours called branches. Each branch has 56 other neighbours called children. The children of two branches are perfectly matched by host edges. A lap around the three branches gives a permutation.

A k-cycle strings together 3k children. Five consecutive children plus the claw give a state. Sliding the window one step is a flip. Each core vertex and its three neighbours in Q determine a claw, and the window identifies the orbit. In the open case k ≥ 3.

Each pentagon vertex has 55 outside neighbours called labels. Match in star order. An orbit of period j has 5j windows of four successive labels, with j ≥ 2 in open components. Each core edge indexes the pentagon formed by the three-edge arc centred on it and the tip joining the ends.

See Study 872, Sections 8–10, and Study 873, Sections 3–5. Reversal does not duplicate an orbit.

# 04   The unit of account

A claw position is a state with a specified core point. M, W and F count positions of periods 3, 4 and 5 respectively. V includes F and every longer period. Each variable below counts windows.

```
M + U = 6N         U = W + V         F ≤ V
```

Count core edges together with their states. A counts edges whose two periods are at least four. A₃₃ and A₄₄ count edges of types 3,3 and 4,4. A₃ᵥ counts edges with one period three and the other at least five. Aᵥᵥ counts edges with both at least five.

Call a pentagon position long if j ≥ 3. L counts all such positions and J those on 4,4 edges. A is local to this study. The nine-cycle count called A in Study 881 is M/9 here.

```
S = J + V          J ≤ L          6N − L = 10 × #(j=2)
```

# 05   Reading both ends of a base edge

Fix a host edge xy. The neighbours of x other than y index rows r, and those of y other than x index columns c. Cell pᵢⱼ is the common neighbour of rᵢ and cⱼ. Girth makes all 56² cells distinct. Any two rows and any two columns carry perfect matchings.

Given the grid edge joining p₀₀ to p₁₁, the following cores share the base edge and its opposite. Their tips are read off from the opposite pairs.

```
Q₀₁    x  r₀  p₀₀  p₁₁  c₁  y      r₁  p₀₁  c₀
Q₁₀    x  r₁  p₁₁  p₀₀  c₀  y      r₀  p₁₀  c₁
```

The states exchange only p₀₁ and p₁₀ and are flip neighbours. Conversely, given xy in the core, its opposite edge uniquely determines this pair. Both endpoint claws and their matching orbits persist.

At x use the order y, r₀, r₁. One window is c₀, p₀₀, p₁₁, c₁, p₀₁. The other extends back one step to p₁₀.

# 06   Edges required by two short returns

Suppose both claw periods at xy equal four. Number four columns by the row-pair permutation and four rows by the column-pair permutation. The two orderings are independent, sharing the starting edge. Use indices modulo four here and in Section 7.

```
p₀ⱼ ~ p₁,ⱼ₊₁           pᵢ₀ ~ pᵢ₊₁,₁
```

For Q₀₁ the pentagon centred at xy has star order x, p₀₁, y, r₀, c₁. Take label r₁ at x. Extend three steps forward and six backward by matching. Here are ten consecutive labels. A tilde denotes host adjacency.

```
p₃₁  r₃  p₃₀  c₀  p₀₀  p₁₁  r₁  p₁₂  c₂  p₀₂
```

The four labels from c₀ through r₁ are the current window. Each step follows a row, column or displayed matching. Period two requires a ten-step return, hence adjacency of the ends. Transpose rows and columns and exchange x with y for Q₁₀.

```
Q₀₁    p₀₂ ~ p₃₁          Q₁₀    p₂₀ ~ p₁₃
```

# 07   The four-cell obstruction

The two solid matching edges are already present. With both dashed return edges from Section 6, p₀₂ and p₂₀ would have two distinct common neighbours p₁₃ and p₃₁. This is a forbidden quadrangle in the host.

Each pair of 4,4 occurrences thus has at least one long pentagon position. Write B for the number of pairs and D for pairs with both positions long. Each occurrence has a unique mate.

```
A₄₄ = 2B          J = B + D
```

Only the four distinct cells and known matchings are needed. One dashed edge alone avoids this particular contradiction. A completion to a Moore graph does not follow.

# 08   Accounting for the obstruction

Each V position has two core neighbours. In counting 2V we include edges to period three that contribute nothing to A, and count an edge between two V positions twice. Adding the 4,4 edges that do not touch V gives an identity.

```
A + A₃ᵥ + Aᵥᵥ = 2B + 2V
E = 2D + A₃ᵥ + Aᵥᵥ          A + E = 2S
```

E measures the overcount from replacing A by 2S. When longer orbits cluster inside the same cores, Aᵥᵥ records a saving in the sharper bound.

A separate restriction comes from Study 881, Sections 7–9. When both periods at a core edge equal three, its pentagon position must be long. Such positions are disjoint from those counted by J.

```
A₃₃ + J ≤ L          A₃₃ + B + D ≤ L
```

We next relate A to U. Counting edge ends alone loses information when few positions are long.

# 09   Restrictions from period three

Let hᵢ indicate period three at cᵢ. Following Study 881, Sections 6–9, put pᵢ = μ(cᵢ,bᵢ), separate from the grid notation. Then hᵢ₊₁ indicates adjacency of pᵢ and pᵢ₊₂.

At c₁ the only undetermined link among the following nine children runs from p₀ to p₂. Its presence closes three laps. Conversely, extending the known window from both ends forces the link in period three.

```
a₀   c₃   c₄   c₅   a₂   b₀   p₀   p₂   b₂
```

All three chords of one parity would make a triangle. When h₁ and h₂ are one, a transposition at their middle edge would require p₀ adjacent to p₃ by the ten-label test of Study 881. They share b₀, another triangle. This explains the disjoint count in Section 8.

```
h₀ + h₂ + h₄ ≤ 2          h₁ + h₃ + h₅ ≤ 2
```

# 10   Reading the core along a claw orbit

Fix a claw X and order the 3k children vᵢ along branches Rᵢ, with vᵢ incident to Rᵢ. Window Qᵢ uses vᵢ through vᵢ₊₄. Read branch indices modulo three and window indices modulo 3k. Here are the core and its periods.

```
X    Rᵢ    vᵢ₊₃    vᵢ₊₂    vᵢ₊₁    Rᵢ₊₁
k    tᵢ    sᵢ₊₃    sᵢ₊₂    sᵢ₊₁    tᵢ₊₁
```

An internal child has its branch and its two adjacent children as neighbours in three windows. In Qᵢ₋₁ and Qᵢ the neighbours of Rᵢ are X, vᵢ and vᵢ₊₃. The two flips preserving a core point and its claw are precisely slides on its claw track. The periods therefore persist across these windows.

Fix one direction per orbit. A state with specified centre occurs once on its track. The two ends of the child path identify the window up to reversal.

# 11   Three restrictions on nine windows

In Sections 11–13 set k = 3 and temporarily replace s and t by indicators of period three. The parity classes in Section 9 give the first two rules. The third comes from successive branch marks.

```
sᵢ₊₁ sᵢ₊₃ = 0        tᵢ sᵢ₊₂ tᵢ₊₁ = 0
tᵢ tᵢ₊₁ tᵢ₊₂ tᵢ₊₃ = 0
```

Recall the argument of Study 881, Section 13. Let uᵢ meet vᵢ and vᵢ₊₄, and yᵢ meet X and uᵢ. In the core order of Section 10, the points p₀ and p₂ of Section 9 are yᵢ and uᵢ₋₁. Thus tᵢ = 1 forces yᵢ = yᵢ₋₁.

Four successive marks identify y₀ through y₄. Then u₀ and u₄ share v₄ and y₀, which are distinct, forcing equality. The edge between v₀ and v₈ now makes a triangle. The last step is specific to nine windows.

# 12   Four integers at a marked centre

Read the six bits h starting at each marked centre and choose the lexicographically smaller direction. The first three scores are tabulated below. Numbering the root zero, the fourth score is 9(h₂ + h₄) − 8. Unmarked centres contribute zero throughout.

```
word       α    β    γ         word       α    β    γ
100000    −4   −4   −4         100110     3    2    1
100001    −3   −3   −2         100111     0    0    0
100010    −4   −1    0         101001     0    0    0
100011    −5   −2   −2         101101     5    2    1
100100     0    0    0         110001    −2   −2    0
100101     3    1    0         110011     1    0   −1
```

Let u and a be one state's contributions to U and A. Summing over the six centres gives at least the following vector coordinate by coordinate. Of 64 words, Section 9 leaves 49 to check.

```
(4u + 12 − 18a,  4u − 9a,  4u − 6 − 5a,  24 − 10u)
```

For 001011, u = 3 and a = 1 give totals (6, 3, 1, −6), with equality throughout.

# 13   An integer certificate for nine steps

On each nine-window track count only scores rooted at X. The node (u,v,r) records sᵢ₊₁, sᵢ₊₂ and the run of ones ending at tᵢ. Choose x = sᵢ₊₃ and y = tᵢ₊₁. The indicator [r>0] is tᵢ.

```
ux = 0       vry = 0       r + y ≤ 3
(u,v,r) → (v,x,(r+1)y)      h = (1,[r>0],x,v,u,y)
```

Rotate to a zero of t. For each of four starts give that node potential zero and all others −300. At each step take the coordinatewise maximum of incoming potentials plus scores, with floor −300.

Lean checks every permitted transition on 16 nodes and nonpositive return potentials after nine steps. Induction bounds each path sum. A separate enumeration of 262,144 word pairs leaves 18,565 admissible pairs. Each coordinate maximum is zero.

# 14   A piecewise upper bound for U

Each marked occurrence contributes once in state order and once in track order. Reversal preserves scores. Comparing Sections 12 and 13 gives three upper estimates and recovers the earlier lower estimate.

```
2U + 6N ≤ 9A          4U ≤ 9A
4U ≤ 6N + 5A          12N ≤ 5U
```

Also U ≤ 2N + A and 2U ≤ 6N + A. Three runs of unmarked positions would force alternation, violating Section 9. This gives the first bound, including the constant masks by inspection. The second counts ends at unmarked points.

Use A = 2S − E for the strongest form. If only S is known, omitting E gives the minimum of five bounds.

```
U ≤ min(9S − 3N,  9S/2,  (3N + 5S)/2,
        2N + 2S,  3N + S)
```

The first inequality and the lower estimate also give 5A ≥ 6N.

# 15   Two numerical thresholds

Take all open components. For the desired strict inequality the second bound gives a sufficient test. We keep the integer rounding.

```
S ≤ 1,420,085,333   ⇒   2U ≤ 12,780,767,997
                    ⇒   U < 6,390,384,000
```

Now 12N ≤ 5U excludes P = 0. For the existence of a Petersen copy alone we may allow a larger S, using 5A ≥ 6N and the identity in Section 8.

```
60P + 10S ≥ 15,975,960,000 + 5E
S < 1,597,596,000   ⇒   P ≥ 1
```

Conversely, if there is no copy, there must be at least 3,195,192,000 core edge occurrences with both periods at least four, averaging at least 1.2 per state.

Both tests need further control of S. We next fix a longer claw orbit and study how period four can occur in neighbouring windows.

# 16   Alternation of period four

In one state let w count periods four and b count adjacent 4,4 pairs. Each run of fours contributes one to w − b, with constant words checked separately. Only exact alternation allows three runs. Put z = 1 then and zero otherwise. Write Z for the sum of z.

```
w ≤ 2 + b + z          U ≤ 2N + 2B + V + Z
```

The other three positions in an alternating state cannot all have period three by the parity restriction. Assign one centre X of period at least five to each alternating state, using any fixed vertex order.

Restore the period notation of Section 10. If window i of a track centred at X is assigned to X, the following conditions hold. Two successive assignments would require the same child period to equal four and differ from four.

```
tᵢ = tᵢ₊₁ = sᵢ₊₂ = 4          sᵢ₊₁ ≠ 4,  sᵢ₊₃ ≠ 4
```

# 17   Fifteen windows and a gap of two

A period-five orbit has fifteen windows, so at most seven can be assigned. Longer orbits allow at most half. Counting period-five positions by F gives a first bound. The illustration only shows seven positions compatible with nonconsecutiveness.

```
30Z + F ≤ 15V
30U + F ≤ 60N + 60B + 45V
```

When X is assigned at both i and i+2, the middle state has the following periods in the order of Section 10. The star indicates a period other than four.

```
(k, 4, 4, *, 4, 4)         k ≥ 5
```

The two branch periods come from opposite windows. The two internal fours are the middle children of those windows.

# 18   Can a middle state be used twice?

Let G count pairs of assignments two steps apart, read in the chosen forward direction. The middle state of Section 17 has just two positions other than four, opposite one another. Suppose both centres witness such a gap. Consider the two flips leading to the adjacent windows along each track.

Flipping a tip makes its two opposite core neighbours tips. Opposite centres therefore have the same pair of claw-preserving flips. The two tracks lead to the same endpoint states, which would have to be assigned to different centres. A fixed centre has only one occurrence in this state.

Thus distinct gaps have distinct middles, each with two 4,4 edges. Three successive windows contain at most one assignment unless both ends are assigned. Summing the triple inequalities gives

```
2G ≤ A₄₄          3Z ≤ V + G
3U ≤ 6N + 7B + 4V
```

# 19   Removing starts with short gaps

Let m count period-three positions in a state and a₃₃ count adjacent pairs of threes. First delete assignments in alternating states with m ≤ 1, charging each to its own state. The remaining alternating states have exactly two threes, with a unique V position as centre.

```
(k, 4, 3, 4, 3, 4)         k ≥ 5
```

On each track simultaneously delete every remaining start with another such start two or three steps ahead. Both distances cannot occur together. Charge each deletion to the very next state. Overlapping windows give the following possibilities for that state, with ξ undetermined.

```
+2      (k, 4, 4, 3, 4, 4)
+3      (k, 4, 3, 3, 4, ξ)
```

In the second row the adjacent threes come from sᵢ₊₃ at the first start and sᵢ₊₄ at the later start. The second window forces the 3,3 edge.

# 20   Bounding charges state by state

Let q count deletions charged to one state. We prove the inequality below. In the absence of charges the parity condition forbids exact alternation of threes, and counting runs gives m ≤ 2 + a₃₃.

```
m + q ≤ 2 + 2a₃₃
```

An alternating state removed in the first round receives its own charge only. A gap of two gives four fours, one three and a unique V centre, hence at most one charge. A gap of three gives adjacent threes. The three cases are disjoint.

In the third case a₃₃ = 1. If ξ equals three, m = 3 and the unique V centre receives at most one charge. Otherwise m = 2 and at most two V centres can receive one each. With the direction fixed, the receiving window and centre determine the start.

Write C for total deletions. Sum the local bound and use M = 6N − U.

```
4N + C ≤ U + 2A₃₃
```

# 21   Rounding on individual orbits

Let K count surviving assignments, so Z = C + K. Survivors are at cyclic distance at least four. Each orbit of period k at least five retains at most the floor of 3k/4. Its remainder is included in O even when there are no assignments.

```
O = Σ (3k mod 4)         4K + O ≤ V
```

A period-five orbit keeps at most three of fifteen windows and contributes three to O, so F ≤ 5O. Multiply the inequality of Section 16 by four and use Section 20 to eliminate deletions.

```
4U + O ≤ 8N + 8B + 5V + 4C
8N + O ≤ 8B + 8A₃₃ + 5V
```

Now A₃₃ + B + D ≤ L gives our second set of main estimates.

```
8N + O + 8D ≤ 8L + 5V
40N + F + 40D ≤ 40L + 25V
```

Rounding before summation retains the period-five term.

# 22   Cost of the extremal pentagon case

Globally substitute N = T − 10P. A positive right side gives another sufficient condition for a copy.

```
80P ≥ 21,301,280,000 + O + 8D − 8L − 5V
```

Suppose P = 0. The 55 labels on each pentagon have no fixed point. At least three labels are outside transpositions. At the minimum on every pentagon, the permutation consists of one three-cycle and 26 transpositions. Each three-cycle contributes fifteen long positions, giving L = 15H = 871,416,000.

```
5V ≥ 14,329,952,000 + O + 8D
V ≥ 2,865,990,400 = 296T/275
```

If all claw periods are at most five as well, F = V and V = 15n for n orbits of period five.

```
24V ≥ 71,649,760,000       9n ≥ T − L
n ≥ 199,027,112            V ≥ 2,985,406,680
```

These necessary conditions do not establish realizability.

# 23   What the bounds still allow

Section 15 gives sufficient tests involving U. Section 22 gives a necessary lower bound for V. Their implications cannot be reversed. J counts only long pentagon positions at 4,4 edges, while V includes all periods of six and above. Reducing the four-cycle count may increase V.

To test the reach of these inequalities, formally give each claw permutation a single 56-cycle and each pentagon permutation a single 55-cycle. The following totals pass the aggregate inequalities.

```
P = 0       N = T       U = V = A = L = 6T
M = W = F = B = J = D = O = 0
```

This is a test of the totals alone. It supplies neither consistent matchings nor a host. Further progress requires constraints on V from the two matching systems induced by the same grid edge, particularly for periods at least six.

Neither U < 6,390,384,000 nor existence or nonexistence of the host is settled.

# 24   Verification and reproduction

P882.lean uses Lean 4.19.0 and Std. Geometry checks the ten-label closure and four-cell contradiction given the indicated edges and returns. State and Track check scores, nine-step potentials and summation. Tail treats consecutive conflicts, cyclic counts and spacing.

Ledger.Local checks receiving capacity across all 729 ternary words. Ledger derives the inequalities and numerical tests from explicit records. The file prints the axiom dependencies of every theorem.

The chart and orbit constructions, encoding as masks, reindexing of scores, pairing and assignment of charges to states are paper arguments here and in the cited studies. Lean does not construct the records from the Moore graph axioms.

Run the following commands inside the extracted archive. The second includes page pixel checks for both PDFs. README.md lists the environment and interfaces.

```
sh replay.sh
PAGES=1 sh replay.sh
```
