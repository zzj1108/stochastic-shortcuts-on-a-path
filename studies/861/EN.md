# Core bounds for Petersen counts

*Peeling, distinct intermediates and pentagon closures*

Zijia Zhang  ·  2026-12-31  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a simple strongly regular graph with parameters (3250,57,0,1). Let P count Petersen copies by vertex set. Use W from Studies 858–860. Take the k-core of each retained oriented chart. Write W(k) for the sum of the positive excesses of the core orders over 144.

## Two main results

```
120P + 26W ≥ 325,113,750.
120P + 3s W + (26−3s) W(s+1) ≥ 325,113,750     (s=1,…,8).
```

Zero copies require W≥12,504,375. If also W≤13,000,000, the 9-cores alone must contribute at least 6,556,875 in excess.

We also bound concentration of high loads using distinct intermediates and prove a parity relation among the 56 pentagons through a specified two-edge path. The upper bound needed to exclude zero copies is still missing.

# 1  What is counted

The host has 92,625 unoriented edges. Each orientation gives a chart defined in Section 3. First remove isolates and components consisting of a single edge. Keep all other components including their leaves. This is the retained graph.

Write m for its order. Repeatedly delete vertices of current degree below k. The final k-core has order m(k), zero if empty. Every induced subgraph of minimum degree at least k survives every deletion. This proves independence of the order of deletion.

```
W = Σ max(m−144,0),      W(k) = Σ max(m(k)−144,0).
W = W(1) ≥ W(2) ≥ … ≥ W(9).
```

## Why keep 144

This cutoff keeps W comparable across studies. For a core excess, peeling may stop on reaching order 144. Any further deletions would leave the excess unchanged at zero.

# 2  Demand in an old grid

For an old edge za label rows by the other neighbours i of z and columns by the other neighbours A of a. Cell x=(i,A) is their unique common neighbour. Girth at least five gives 56² distinct cells, each with 55 internal neighbours, one per other row and column. Write H for internal adjacency. Flip the diagonals to obtain K.

```
K((i,A),(j,B)) = H((i,B),(j,A)).
d(x,w) = Σy H(w,y)K(x,y),      b(d)=d−(d mod 2).
```

Each start x has 55 targets in K, adjacent or reached through a unique internal intermediate w. Each first step xw is a slot of load d≤54. The sum B(x) of b over its slots is even and at most 54.

For fixed w the loads are degrees in K restricted to its 55 internal neighbours. At most 54 are odd. Each copy through za corresponds to a double-diagonal rectangle giving four direct routes, as in Study 857, Section 3. Write p(za) for their count.

Count direct routes by directed starts. Total load is 3136×55−4p(za). Removing one unit for each of at most 3136×54 odd entries gives

```
Σx B(x) + 4p(za) ≥ 3136.                                      (1)
```

# 3  Charts and the two readings

Rebase to the oriented edge (i,z). Write Qaj for the row permutation of the matching from column a to a different column j. Flags are ordered pairs of distinct cells in a row. Define adjacency in G(i,z) by

```
F=((x,a),(x,s)),          F′=((q,j),(q,t)).
x≠q,   a≠j,   Qaj²(x)=q,   Qsj(x)=q,   Qat(x)=q.
```

Inverting gives symmetry. Set u=Qaj(x). The old flipped target is the new cell (q,j), since (x,a) meets (u,j) and (u,a) meets (q,j). A return q=x gives a direct route. Otherwise w=(x,s) is the intermediate and t is unique. See Study 858, Sections 4–6.

In host vertex names the two readings of the same slot xw give

```
G(i,z)     (A,w)          G(A,a)     (i,w).
```

Transposition preserves K. Both flags have degree d(x,w). The row label and first column recover the start and old base. Each flag occurs once across all double readings.

# 4  Pentagons through one path

Fix an unoriented two-edge path i,x,A. For each z in N(i) other than x, there is a unique a in N(A) other than x with za an edge. Indeed z and A are nonadjacent and a is their unique common neighbour. Interchanging the ends gives a bijection.

Each closing edge gives a pentagon x,i,z,a,A. Regard the 56 closures as vertices of a complete graph. Choose different closures za and uv with z,u on one side and a,v on the other. Write μ for a unique common neighbour.

```
j = μ(z,v),       B = μ(a,u),       y = μ(j,B).
```

The crossed pairs z,v and a,u are nonadjacent. Equality of j and B would give z,u two common neighbours. The path j,z,a,B excludes adjacency of j and B. Solid edges show the pentagons. Dashed edges show the links through j and B.

# 5  Loads as colour degrees

In the old grid at za the start is x=(i,A) and the other corners are u=(i,B), v=(j,A), y=(j,B). The edge uv makes y a flipped target. Conversely every flipped target recovers the two corners and the other closure. Swapping closures preserves y and the unordered pair of intermediate labels j,B.

Colour this complete-graph edge with a direct symbol if x meets y. Otherwise use w=μ(x,y), a neighbour of x other than i,A. Symmetry makes this an undirected edge colouring.

```
deg_w(za) = d(x,w)     in the grid at za.
```

## Propagation from one closure

A slot used d times forces d different other pentagons to use the same xw. More generally, r closures of colour degree at least k send at least r(k+1−r) edges of that colour outside their set, since at most r(r−1)/2 edges are internal.

# 6  Two handshakes

Fix i,x,A,w. In colour w on the 56 closures, the handshake lemma makes the number of even degrees even. Any even load therefore has a mate. Zero loads are included.

Now fix the old base za and internal intermediate w. Among its 55 internal neighbours an odd number have even load, hence at least one. This gives at least 290,472,000 even slots over all bases.

```
92625 × 3136 = 290472000
```

Each slot determines the unoriented path i,x,A and w. Pairing within groups by the first handshake yields at least 145,236,000 pairs of slots with no slot reused.

## Scope of this count

Mates lie at different closures with the same start and first step. Pairing need not be canonical. Both loads may be zero, so the count alone gives no such number of repetitions or copies.

# 7  Coverage by distinct intermediates

Use the criterion in Study 860, Section 17. In each old grid let Y be the starts with at least one slot of load d≥16 whose two flags both belong to original retained components of order at least 401. Put J=Σ card(Y). Measure these components before any further peeling.

Choose T⊆Y. Let N(T) be the union of open H-neighbourhoods of vertices of T. It may meet T. Minimize separately for each old edge.

```
U = Σ min(T⊆Y) { card(N(T)) + 54 card(Y∖T) }.
U ≤ 54J.
```

Choose one even-load neighbour as witness per intermediate. Intermediates outside N(T) must choose outside T. At a start the count of even slots equals B(x) plus the direct count, since total load is 55 minus the direct count.

```
Σ(x outside T) B(x) + 4p(za) ≥ 3136 − card(N(T)).             (2)
```

# 8  The gain from overlap

Use the earlier charges in this section only. Put g=max(b−14,0). Charge b+g up to order 400 and b−g above it, with zero for removed isolates and single edges. Each chart pays at most 1396+17 max(m−144,0) by Study 860, Sections 11 and 17.

At each start the two readings pay at least 2B outside Y and 14B/27 inside, since b≤54 and b−g≥14b/54. Add 14 times (1) and 40 times (2). Each start in Y outside T needs at most 40×54 extra units, giving

```
54×3136 ≤ 27 D′(za) + 216p(za)
             + 40 [card(N(T)) + 54 card(Y∖T)].
```

Here D′ sums the two readings over all slots of the grid. Summing over old edges with 15 per copy gives

```
27(120P + 17W) + 40U ≥ 27 × 322335000.                        (3)
P=0, W≤13000000    ⇒    U≥68401125.
```

# 9  Coverage of a rectangle

Write t for the size of T, R and C for the sums of squared row and column counts, and e for its internal edges. For w in N(T) let a(w) count its neighbours in T. Distinct cells sharing a row or column, or adjacent, have no internal common neighbour. Every other pair has exactly one. Thus

```
Σ a = 55t,           Σ a² = 56t + t² − R − C − 2e.
```

When a≤k the inequality a(a−1)≤k(a−1) gives

```
t²+t−R−C−2e ≤ k [55t−card(N(T))].                              (4)
```

## Seven rows and eight columns

If Y contains a full 7 by 8 rectangle, take it as T. Then t=56, R=448, C=392 and a≤7. Each cell has at most six neighbours inside the rectangle, so e≤168.

```
card(N(T)) ≤ 2792 = 54 × 56 − 232.
```

This reduces the coverage term U for this grid by at least 232 units compared with 54 times the number of starts.

# 10  Paying for deleted vertices

We now turn to the main inequality. In each retained chart choose any deletion sequence with degree at deletion at most 13. Write n for the remaining order and E for the number of edges removed, each counted once.

Use one mark j throughout each chart, chosen by n in Section 15. Put q=j/100 with positive marks ranging from 47 to 96. Take T₀=13.5. Evaluate these continuous charges at nonnegative integer degrees.

```
c₀(d) = max(d, 2d−T₀).
a(j) = 1.2209−0.94q,     cⱼ(d) = min(d, max(T₀, a(j)d))    (j>0).
```

The two readings of a slot use its original degree d. Write fⱼ(d) for zero when d≤1 and cⱼ(d) otherwise. The remaining graph instead uses cⱼ on current degrees, including degrees zero and one.

Once selected from the final order, the mark applies to the original chart without any changes during deletion.

# 11  A lower bound for the pair

Let j and k be the two chart marks for a paired slot and put q=j/100, r=k/100. The original degree is d on both sides. We claim

```
fⱼ(d)+fₖ(d) ≥ (2−2qr)b(d).                                  (5)
```

For d≤1 both sides vanish. A zero mark contributes an extra max(d−T₀,0) covering any discount on the other side. When both marks are positive,

```
a(j)+a(k)−(2−2qr) = 2(q−0.47)(r−0.47) ≥ 0.
```

Each positive mark gives cⱼ(d)≥a(j)d. Using b(d)≤d proves (5). The marks can differ because the two charts can have different deletion orders and final sizes.

## The chart estimate to be proved

Let C be the sum of charges on the remaining graph. We first prove

```
C + 23072 q² ≤ 1381 + 26 max(n−144,0).                       (6)
```

Section 16 lifts (6) to the original chart. The squared term accounts for reuse of each chart across 56 old grids.

# 12  Projection after peeling

Work in a reindexed grid. Give the surviving flags nonnegative integer weights. At each cell sort weights of flags having that first cell in decreasing order. Let Xk be the kth value, padded by zero. Let Yk indicate at least k occurrences as a second cell.

The source first cell of a directed flag edge meets the target second cell. A source flag and target row determine the target flag by the two crossed matchings, and conversely. Records over one directed H edge thus form a matching. Deleting vertices preserves this property.

Write L for the weighted current degree sum, t for the sum of squared weights and u for total weight. A target cell with k available positions uses at most the top k source weights.

```
L ≤ Σk Xkᵀ H Yk,      Σk ‖Xk‖²=t,       Σk ‖Yk‖²=n.
D = Σk (Σ Xk)(Σ Yk) ≤ yu ≤ nu,          y = Σ Y₁.           (7)
```

Here y counts distinct second cells. We keep this sharper upper bound near order 144.

# 13  An integer residual

Put M=2H+I. Write J₀ for all ones, R and C for whole-row and whole-column summation including the cell. Section 9 gives

```
H² + H + R + C = 56I + J₀,       M² = 225I + 4(J₀−R−C).
A = 98M−3J₀,          XᵀAY ≤ 735(‖X‖²/r+r‖Y‖²).
```

On zero-sum vectors M has norm at most 15. On constants its eigenvalue is 111. Thus A has norm at most 1470. For any r>0 use (7) and drop a nonnegative diagonal term to get

```
L ≤ (15/4)(t/r+rn) + 3D/196.                                 (8)
```

Write X,Y for the first layer and a=ΣX, y=ΣY. Put v=MY−15X. At a cell with X=Y=0 the residual is even. The only integer violating v²≥10v−24 is 5. Thus pointwise

```
v² ≥ 10v−24−X−Y.
```

Sum using Σv=111y−15a and expand the square. Each of the two sums of squared line totals is at least y²/56. This yields

```
S = 3136 [10(111y−15a)−24×3136−a−y] −12096y²+2880ay.
960 [735(‖X‖²+‖Y‖²)−XᵀAY] ≥ S.                               (9)
```

# 14  Three critical orders

For n≤686 use mark zero. Double the weights of the h flags of current degree at least 14 and give all others weight one. Then u=n+h, t=n+3h and C=L−13.5h. After D≤nu the bound in (8) is affine in h. Test 0 and n.

```
C/n ≤ max(Rn+3.75(r+1/r), 2Rn+3.75(r+4/r)−13.5).
Rn = 3n/196.     n=1…142,146…400   r=1.     n=401…686   r=2.
```

Multiply by n and subtract the right side of (6). The maximum of the two convex quadratics is nonpositive at both ends of each interval. Order zero is immediate.

## Orders 143, 144 and 145

For h≥18 use r=6/5. The coefficient of h is negative, so substitute 18. For h≤17 add (9) on the first layer to the r=1 estimate elsewhere.

```
196 C ≤ 1470n − 441h + 3y(n+h) − max(S,0)/960.
```

For y≤136 use that cap. Otherwise S decreases in a, so use a≤162. Drop the combined nonpositive h term and relax max(S,0) to S. The resulting right side is convex in y. Testing 137 and 145 proves (6).

# 15  Marks at larger orders

For positive marks put a=a(j). Use weight one only on the h flags for which ad>13.5 and zero elsewhere. Then t=u=h and C≤13.5(n−h)+aL. The two endpoints in h give

```
C/n ≤ max(13.5+3.75ar, a(Rn+3.75(r+1/r))).
n                    j             r
687…931              47            5/9
932…1197             55            12/13
1198…1291            66            12/13
1292…1352            70            10/11
1353…1414            72            12/13
1415…1511            75            6/7
1512…1695            79            7/9
1696…2167            86            2/3
2168…2700            96            2/3
```

For each row test both endpoints in both terms, comparing n times the bound plus 23072q² with 26n−2363 by convexity. The choices suffice. Optimality is not claimed.

For n≥2701 keep j=96. The cap d≤54 gives C≤17.199n. The estimate (6) holds at the initial order and the slope is smaller thereafter.

# 16  Three units per removed edge

Record two numbers d and t per originally retained vertex. For a deleted vertex d is its degree at deletion. For a survivor it is the degree at stopping. The number t counts neighbours already lost at that time. Original degree equals d+t.

All slopes of cⱼ lie between zero and two, and cⱼ(d)≤d when d≤13. Hence

```
fⱼ(d+t) ≤ cⱼ(d)+2t.
fⱼ(d+t) ≤ d+2t                 (d≤13).
```

Each removed edge contributes to d at the endpoint deleted first and to t at the other. Let F sum the original charges within this one chart.

```
Σ(all) t = E = Σ(deleted) d,             F ≤ C + 3E.
F + 23072q² ≤ 1381 + 26 max(n−144,0) + 3E.                     (10)
```

This step accounts for edges crossing the boundary of the final graph. Using original degrees directly in the projection estimate for survivors would miss them.

# 17  Reuse across old bases

In an old grid za use qᵢ for the normalized mark of G(i,z) and r(A) for that of G(A,a). All slots at a start (i,A) have this pair of marks. In any order take v(x) from B(x), cutting the total at 3136.

```
3136−4p(za) ≤ Σv ≤ 3136,     0≤v≤54,     Σv² ≤169344 <412².
```

Let U₁ and U₂ be the two sums of squared marks. Every row-column combination occurs once. By Cauchy's inequality

```
Σ(qᵢ r(A))² = U₁U₂.
2 Σ v qᵢ r(A) ≤ 824 √(U₁U₂) ≤ 412(U₁+U₂).
```

The coefficient on the right in (5) is nonnegative. Replace B with v and let D sum both original charges over the grid.

```
6272 ≤ 8p(za) + D + 412(U₁+U₂).
```

Each chart appears as a label in 56 old grids and 412×56=23072. Combining with (10) cancels the mark terms exactly.

# 18  From deletions to cores

Sum over the old bases. Each flag is charged once by Section 3. Every Petersen copy has 15 edges. With n and E measured at stopping in each chart, this gives

```
120P + 26 Σ max(n−144,0) + 3 Σ E
    ≥ 6272 × 92625 − 1381 × 185250 = 325113750.                (11)
```

With no further deletions this reads

```
120P + 26W ≥ 325113750.                                       (12)
```

## Stopping at 144

Fix s from 1 through 8. While the order exceeds 144 and a vertex of degree at most s exists, remove one such vertex. Each deletion reduces excess by exactly one and removes at most s edges. The final excess agrees with that of the full (s+1)-core.

```
Σ E ≤ s [ W − W(s+1) ].
120P + 3s W + (26−3s) W(s+1) ≥ 325113750.                     (13)
```

Beyond 8 the core coefficient turns negative, so this substitution no longer gives a lower bound on core excess.

# 19  How much of the cores must survive

Assume P=0 and W≤13,000,000. Insert the cap on W in (13) and round up for each core separately.

```
k                 2             3             5
W(k) ≥        12439729      12355688      12079554
k                 7             9
W(k) ≥        11389219       6556875
```

For example, when s=8 the contribution of 24W is at most 312,000,000. Twice the 9-core excess must cover the remaining 13,113,750.

## A second reading

If P=0 and every k-core has order at most 144, only W remains on the left of (13). Three thresholds are

```
W(2)=0      ⇒   W≥108371250.
W(3)=0      ⇒   W≥54185625.
W(9)=0      ⇒   W≥13546407.
```

W(k) takes the excess separately in each chart before summing. A core may have several components. None of these numbers describes the size of a single component.

# 20  Consequences for copy counts

Equation (12) gives a lower bound on the copy count for any specified W.

```
P ≥ max(0, ceil((325113750−26W)/120)).
W ≤ 7143499       ⇒   P ≥ 1161524.
W ≤ 11938333      ⇒   P ≥ 122643.
W ≤ 12504374      ⇒   P ≥ 1.
```

The last range extends that of Study 860 by 566,041 integers. At W=12,504,375 equation (12) permits P=0. In that event (13) forces W(9)=W.

Every retained chart of order above 144 would then already have minimum degree at least nine. One possible deletion would strictly reduce the 9-core excess.

# 21  Formal scope

P861.lean uses Lean 4.19.0 and Std. Its 71 theorems include lemmas reused from the preceding studies. Charges are scaled by 10,000 and scales use integer numerators and denominators.

## Main entry points

The lemma firstLayer checks the integer residual gain. The proofs refineSum and boundary handle critical layers. Core.estimate collects the order ranges. Trace.chargeBound adds the deletion records. Given grid lists, traces and incidence counts, fromTraces proves (11). The proofs untouched and coreProfile yield (12) and (13).

The theorem pairCount checks the count from two degree listings. The lemma collisions checks the neighbourhood deduction. The proof coverBound takes the aggregate alternative charge bound from Study 860 as input.

## Paper arguments

Constructing the lists, identifying the closure colouring, supplying grid moments and matching projections, recording a peeling sequence and obtaining incidence identities remain paper arguments. The proof does not start directly from the strongly regular graph axioms.

# 22  Independent checks

The script check.py uses exact rational arithmetic for orders 0 through 2700 and the linear tail. For small h at orders 143, 144 and 145 it enumerates both first-layer totals. The pair tests include all combinations of 51 possible marks on each side and degrees 0 through 54.

```
51 × 51 × 55 = 143055.
```

## Cross-checks on graphs

The program reconstructs 30 closure pairs in the Petersen graph and 15,750 in the Hoffman–Singleton graph. All have the direct colour. Separate random colourings only test parity identities in the presence of other colours.

A further 104 synthetic peeling tests check the deleted-edge accounts and compare early stopping with full core extraction. These graphs test the deletion algorithm. Neither the small Moore graphs nor simulated data stand in for the hypothetical degree-57 graph.

# 23  What remains

Any zero-copy case must meet all three constraints

```
W ≥ 12504375.
24W + 2W(9) ≥ 325113750.
459W + 40U ≥ 27 × 322335000.
```

The first two limit what can be supplied by low-degree vertices. The third limits how much sharing of intermediates is possible among exceptional starts. Closure colouring also pairs the even loads for one first step along each fixed two-edge path.

## An upper bound is still missing

The absolute cap W≤23,937,264,000 from Study 860 remains far above 12,504,374. We have no proof that W lies near its lower endpoint. The numerical results on the 9-core and coverage use the additional cap W≤13,000,000.

A further question is which even loads in a closure group must persist after peeling. A positive even load is at least two. This alone does not guarantee survival in a 9-core.

Unconditional positivity of the Petersen count and existence of the host remain unresolved here.
