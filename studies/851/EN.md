# A joint bound for copies and corrections

*Exterior adjacency kernels and common covers*

Zijia Zhang  ·  2026-12-30  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Suppose a simple strongly regular graph with parameters (3250,57,0,1) exists. Must it contain a Petersen graph? We give a necessary condition that eliminates an interval of zero-copy parameters left open by Study 850.

## Main result

Count induced Petersen vertex sets by P. Each unordered nonedge has a transport table. Let B count tables in which the number of even permutations is odd, d count nonzero corrections, and L denote the nonnegative loss from repetitions and cancellations. With the graph inputs of Section 2 we obtain

```
B = 0   or   B ≥ 1352                  30P + d ≥ 1352 + L
```

If P vanishes and B is positive, the number F of separated triples of odd weight reaches 452. In particular the earlier critical decomposition into 432 edge-disjoint triangles cannot arise from these transport data.

## Method and limits

The central lemma permits odd edges and a matching of direction edges outside a proposed cover. When the cover and endpoints of the residual edges occupy at most 85 vertices, the exterior adjacency matrix misses at most one binary dimension. Under the conditions of Section 7 both types of residual edges vanish.

Zero copies remain possible under the bounds. Existence of the host is undecided. The Lean file checks the numerical certificates and several algebraic implications. Section 11 lists the inputs still justified on paper.

# 1  From nonedges to triples

## Transport tables

Write A for host adjacency. The degree is 57. Adjacent vertices have no common neighbor and distinct nonadjacent vertices have one, called their center. Thus there are no triangles or quadrangles. For a nonedge uv, fix the center and pair the other 56 neighbors along the unique matching. This gives a bijection from the neighborhood of u to that of v.

Compose around three pairwise nonadjacent vertices with no common center. Removing three specified fixed points leaves a permutation of 54 symbols. Each table admits 3080 choices of third point. A change of origin or orientation gives conjugation or inversion. Let e count even permutations and t count all transpositions in the cycle decompositions.

## Keeping the correction

Write p for copies containing the pair. Choose two of the 56 matching edges. Joining the two cross pairs via their centers gives 1540 hexagons in all. If the common neighbor of these added centers touches the original center, Studies 442 and 443 identify a Petersen copy. Otherwise this records one transposition at a separated third point by the transport description of revised Study 621. Each copy contributes 30 nonedges. Write δ for the correction.

```
p + t = 1540       δ = t − e       p + δ = 1540 − e
∑ p = 30P          L = 30P + d − b ≥ 0
```

Here b counts deviations of e from 1540 and m counts odd corrections. Each deviation needs at least one copy incidence or a nonzero correction, giving nonnegative L. An odd table also needs odd multiplicity or an odd correction. Thus B is at most both b and 30P+m.

Weight an unordered separated triple by its transposition count less its evenness indicator. Let F count odd weights. If n counts odd terms at a nonedge, let J sum the floors of n divided by two over all tables. Counting each triple three times gives 3F=m+2J.

# 2  Binary graph inputs

## A separate graph assertion

Let H have the odd tables as edges. On host edges D reads AH and elsewhere it is zero. Matrix products and sums are over the binary field. Degrees, weights and costs use ordinary integers. Write I for identity, U for the all-ones matrix and N for I+A.

Studies 639, 651, 655 and 751 give a symmetric zero-diagonal H on host nonedges with even rows and even B. Asymmetric D already requires B at least 1660 by Study 779. Thus in the range 0<B<1352 assume D symmetric and use

```
AHA = 0          H + AH + HA = NDN          D = Dᵀ
```

Sections 3 through 9 use just these binary conditions and the host parameters. We prove that nonempty H cannot have degree sum R at most 2700. Even B then yields the claimed result.

For a direct parity check, order each neighborhood and take a sign bit for each nonedge matching. A separated transport has sign bit the sum of its three bits. A table has even length, so counts of both signs have the same parity. Each triple occurs in three tables and each nonedge bit occurs 3080 times in the triple sum. Thus B is even.

## Projection identities

Use k and a for the local degrees of H and D and R and T for their sums. In the neighborhood of a center x the odd-degree vertices of the induced H graph (the angular graph) are precisely row x of D. Thus a is even. By symmetry of D each incident direction needs an H partner. Different centers use distinct partners, so a is at most k.

```
R = 2B       T ≤ R       V = H + ND       AV = AH = VN
```

Indeed A squared equals A+U, so AN=U and UD=0. Expansion gives the second display. V has even rows and agrees with D on host edges since AD vanishes there. In particular a zero row of V has a equal to zero.

# 3  Two budgets in one neighborhood

## Row estimates

At root x write k and a for its degrees and K=k+a. At a host neighbor y let b=k(y), let c and s sum k and a over the neighbors of y, and let v be its V row weight. Row y of ND has weight exactly s by the two-step argument of Study 752. The a(y) returns cancel and the remaining endpoints are distinct and disjoint from the D row.

```
v ≤ b+s       c ≥ s+k−a       q = min(112,58+k−a)
```

For nonzero v at most 56 the row times N weighs at least v(58−v), giving c at least 112. Count exterior contacts and subtract ordered collisions. Each nonadjacent pair costs at most two and internal directed edges cancel in the subtraction. The argument in Section 7 applies to closed as well as open neighborhoods. For v at least 58 we have c+b at least 58+k−a.

If the AH row is nonzero it is a kernel word for A by AHA=0 and weighs at least 58. At a support point all 57 neighbors need distinct further support points. Thus c+s+b reaches 114. For a zero AH row, cancellation of the root row gives c at least 2k. A surviving V row then weighs at least 58. If V vanishes then b=s and s is at least a. So zero V rows cost at least 2K in the second budget and the rest at least min(114,58+2k).

## Summing over the 57 neighbors

Let z and r count neighbors with zero V and zero AH rows respectively, so z is at most r. The integer identity A²+A=56I+U gives

```
∑(c+b) = R+56k        ∑(c+s+b) = R+T+56K−(Aa)(x)
```

# 4  A surcharge from direction neighbors

## Grouping and replication

If row y of V vanishes, its H partners at each adjacent center x are exactly the D neighbors of x, by reading V=H+ND entrywise. Its own direction degree is zero, so no self-entry is included. Let f(z) round z up to an odd integer, including z itself.

```
f(z)=z+1−(z mod 2)          k(x) ≥ ∑ f(z(y))   [y in D(x)]
```

At every direction neighbor y the angular group of x centered at y has odd degree and includes all z(y) zero-row neighbors. These groups are disjoint. Set the price p\* equal to k+az. Summed over vertices, az exactly accounts for k on zero rows of V. Summing p\* only at positive a therefore costs at most R.

## Iterating a lower bound

Suppose k+2f(z) reaches m₀ at every direction-active point. A direction neighbor has nonzero AH row, so c+b reaches 58+b, with q already paid. Summing the surplus and applying grouping gives the extra amount E below. Also (Aa)(x) reaches 2a since positive D degrees are even.

```
E = max(0,(58+m₀−q)a−2k)
(2k+a)z + (57−z)q + E ≤ R+56k
2Kz + (57−z) min(114,58+2k) + 2a ≤ R+T+56K
```

Starting at zero with R and T at most 2700, the finite tests in Section 5 give successive floors of 14, 16 and 18. Each step uses only the preceding floor.

# 5  Bounding total direction degree

## Reproducing the local search

Move each inequality into the form P₁z+Q₁(57−z)≤C₁. Use lower bound zero if 57Q₁≤C₁. Otherwise mark the case impossible with 100 when Q₁≤P₁. In the remaining case use the expression below. Take the larger of the two lower bounds.

```
1 + floor((57Q₁−C₁−1)/(Q₁−P₁))
```

Substitute 2700 for R and a cap for T. Enumerate even k from 2 to 76 and even a from zero to min(k,56). At k at least 78 the local lower bounds below are immediate. Use m₀=18. For positive a and z at most nine, price is at least 16 and the following linear cuts hold.

```
T cap         p* + βa ≥ α          10p* + γa ≥ η
2700          p* + 4a ≥ 70         10p* + 29a ≥ 568
 666          p* + 2a ≥ 64         10p* + 10a ≥ 480
 540          p* +  a ≥ 60         10p* +  5a ≥ 450
```

## Aggregating the cuts

Let u count this class and h sum its direction degrees. Write l for the remaining direction degrees, where p\* is at least 11a. On the orthogonal complement of constants the host eigenvalues satisfy λ²+λ=56, hence are at most seven. Decomposing the indicator of the class bounds its internal directed host edges by 7u+50u²/3250. The internal directions form a subset and crossing edges cost at most l.

```
T=h+l       65(h−l) ≤ 455u+u²        16u ≤ R
αu+11l ≤ R+βh       ηu+110l ≤ 10R+γh
```

The first cut gives 65αu≤175500+β(455u+u²). On 0 through 168 this yields caps 71, 55 and 51 in order. Each satisfies (110+γ)(455+cap)≤130η. Double the second cut and eliminate h−l to obtain (110−γ)T≤20R. The successive caps are 666, 540 and 514.

# 6  Edges outside the proposed cover

Let W contain the vertices with K at least 60 and write w for its size. H and D have disjoint edges. At most w(w−1) incidences are internal and every crossing edge is counted on both sides. Hence

```
60w ≤ R+T ≤ 3214       121w ≤ R+T+w²       w ≤ 39
```

## Endpoint tests

Outside W a neighbor with zero AH row costs at least min(2K,114) in the second budget. A surviving V row costs at least 2k+58 and a≤k. All other neighbors cost at least 114. At K=58 the total reaches 6498, exceeding 3214+56×58. It suffices to use K at most 56.

```
2Kr + 114(57−r) ≤ 3214+56K          r ≥ z
```

Use the grid in Section 5 with cap 514 and add this inequality. For positive k the three tests below follow. Lower bounds on the zero counts suffice since the tests are triggered by upper limits.

```
r < k  ⇒  r ≥ 30
a > 0, z+a ≤ k+1  ⇒  z ≥ 31, k−a ≤ 38
a > 0, k−a ≥ 30, z ≤ 39  ⇒  z ≥ 31
```

On an H edge xy outside W take x of larger k, allowing a tie. Each zero AH neighbor requires a further H partner at coordinate y. The witnesses are distinct by absence of quadrangles. Thus r(x)<k(y)≤k(x), giving k at least 32 at both ends.

For a D edge outside W take x of larger k−a. Grouping gives z(x)≤k(y)−a(y)+1 and conversely. Test two gives z(x) at least 31, forcing the difference at y to reach 30 and z(y) at most 39. Test three gives z(y) at least 31. Both degrees k reach 32. Two such edges sharing an endpoint would require k at least 62 there by grouping.

Let M collect the endpoints of both kinds of exterior edges, Y=W∪M and Z its complement. On W we have k at least 30, on M at least 32.

```
32|Y| ≤ 2700+2w       32|Y|+28w ≤ 3214       |Y| ≤ 85
```

# 7  The exterior adjacency kernel

## Common cover lemma

Consider the symmetric binary system of Section 2. Partition the vertices into W, M and Z with Y=W∪M of size at most 85 and W of size at most 39. All H and D neighbors of Z lie in W. Assume that D induces a matching on M and no host closed neighborhood of a vertex of M lies in Y. Then W meets every edge of H and D.

Section 6 supplies the last hypothesis. If all 58 vertices of a closed neighborhood lie inside Y, its center has at most 27 possible H partners there, short of the 32 required on M. We prove the lemma here and in Section 8. Write Γ for the open host neighborhood.

```
C = A[Z,W]          Q = A[Z,M]          K₀ = ker [C Q]
```

## A gap in possible weights

For an s-set X in Y let i count internal directed edges. Let j count contacts with X at an exterior vertex. Sum outside X. Internal adjacent pairs have no common neighbor and any other ordered pair of distinct vertices contributes at most once.

```
∑ j = 57s−i           ∑ j(j−1) ≤ s(s−1)−i
∑ (j mod 2) ≥ ∑ (j−j(j−1)) ≥ s(58−s)
```

For a kernel support X every exterior odd contact lies in Y. Hence s(59−s) is at most 85 and a nonzero word weighs one or at least 58. Without a singleton, two independent words and their sum would weigh at least 174 together. Each coordinate contributes at most twice, giving only 170.

For a singleton x its closed neighborhood lies in Y, so x lies in W. Clear coordinate x from a putative independent word. It cannot be a second singleton since two distinct closed neighborhoods have union of size at least 114. It weighs at least 58 and must contain some y in Γ(x).

Of the other 56 neighbors of y at least 29 lie outside Y. Each needs a further support point, necessarily outside the closed neighborhood of x. These points are distinct by absence of quadrangles, with only 27 slots available. Thus the kernel has dimension at most one.

# 8  Eliminating the two residual blocks

## Removing the direction matching first

Take a column t on Z with Cᵀt=0 and put u=Qᵀt. The transpose image is the orthogonal complement of the kernel. Thus u is unrestricted for zero kernel or a singleton on W. Otherwise a generator g weighs at least 58 and u ranges over the hyperplane orthogonal to its restriction to M. That restriction weighs at least 19.

Test the ZZ block of H+AH+HA=NDN against t and another column t′. The left side vanishes since H contacts Z only via W. Only the directions within M survive on the right.

```
uᵀ D[ M,M ] u′ = 0
```

An edge ij of the matching is detected by two unit columns in the unrestricted case. For a hyperplane choose a support index p of g on M different from i and j. Use eᵢ+gᵢeₚ and eⱼ+gⱼeₚ. All added terms vanish by the matching and zero diagonal, leaving one. Thus W covers D.

## Removing the odd edges

Subscripts now indicate blocks. Set O=Z∪M and expand the OO block.

```
B₀=A[O,W]      J₀=D[W,W]      E=D[O,W]      R₀=H[O,O]
X=H[O,W]+(I+A[O,O])E       A₀=A[O,O]
B₀Xᵀ+XB₀ᵀ+R₀+A₀R₀+R₀A₀ = B₀J₀B₀ᵀ
```

Only the MM block of R₀ can survive. Apply t on the right in ZZ and MZ. Put b₀=X[Z,W]ᵀt to obtain

```
Cb₀=0          H[M,M]u=A[M,W]b₀
```

When C is injective the block kills a subspace of codimension at most one. Otherwise the kernel comes from a singleton on W, so u is arbitrary and the right side spans at most a line. In either case rank is at most one. A nonzero symmetric zero-diagonal matrix has a rank-two principal submatrix. This proves the lemma.

# 9.1  Constraints from private neighbors

The lemma gives R₀=0. We no longer need M. For i in W at least 58−w of its 57 host neighbors lie outside W and touch no other member of W. Each other vertex of W rules out only itself if adjacent to i and only a common neighbor otherwise. Call the surviving vertices private neighbors of i.

## Reading an internal matrix

At each private neighbor y the B₀ row is a unit row. Its E row is zero by even degree. Pick one corresponding row of X for each i to form S. In the block identity from Section 8 restrict first to the chosen rows and columns and then just to the chosen columns. This yields

```
S+Sᵀ=J₀             B₀Sᵀ+X=B₀J₀             X=B₀S
```

Every private neighbor reads the same row for its vertex. The diagonal of S vanishes since H vanishes on host edges, the E row vanishes and A₀E on host edges vanishes by the triangle condition.

## Suppose S selects a host nonedge ij

For each private neighbor y of i, the center c of y and j lies outside W. Group nonneighbors of y in W by their center with y. In the group at c the H row of y has even weight since D(c,y) vanishes and W covers H. The corresponding E row in A₀E also has even weight there since W covers D and rows are even. Uniqueness of centers separates the groups.

There is another selected vertex l in the same group. It cannot touch i without forming a quadrangle. Different y give distinct l since j,l recover c and i,c recover y. Including j gives at least 20 selected nonneighbors. Selection on nonedges is symmetric because J₀ uses host edges only. At least 20 rows therefore have this property.

# 9.2  The cost contradiction and recovery

## Nineteen readings of the same row

Let eᵢ be the weight of column i of E. For each row just obtained the V row weights at its private neighbors have a common value vᵢ. Indeed

```
V[O,W]=X+B₀J₀=B₀Sᵀ              V[O,O]=B₀Eᵀ
vᵢ=wt(S[:,i])+eᵢ                 20 ≤ vᵢ ≤ 38+eᵢ
```

This value is even. Sections 3 and 7 give c(y) at least vᵢ(58−vᵢ) at each private neighbor y, using zero above 58. Select 19 of them. Their host neighborhoods are disjoint away from i. Thus

```
19vᵢ(58−vᵢ) ≤ 2700+18k(i)           k(i)+38eᵢ ≥ 653
```

The last step rounds up for eᵢ from zero to 17 and even vᵢ from 20 to 38+eᵢ. It is automatic for eᵢ at least 18. Each crossing direction contributes twice to total degree. Summing over 20 rows is impossible.

```
13060 ≤ R+38(T/2) ≤ 2700+38×257 = 12466
```

## When only host edges remain

Hence S is supported on host edges. On crossing host edges B₀S vanishes and X equals E. Thus E vanishes. The private rows give even rows of S and the parity of J₀ gives even columns. Extend S by zero and put

```
R′=H+AS+SᵀA+S+Sᵀ            AR′A=0
```

R′ is confined to W. The second identity uses AHA=0, A²=A+U and even columns. Testing at private pairs gives R′=0. On host edges this forces symmetry of S and hence D=0. As in Study 665, we now have H=AS+SA and AH=AS+ASA.

On a host edge xy, ASA counts walks of length three with middle edge in S. Absence of quadrangles forces the first step to y or the penultimate vertex to be x. Both groups have even size and can overlap only at yx. Thus D(x,y)=S(y,x), forcing S and H to vanish, a contradiction.

# 10  Consequences for Petersen copies

## Two branches

For positive B the case R≤2700 is excluded. Since B is even the next possible value is 1352. When B vanishes Study 791 gives b at least 2229. Thus both branches force b at least 1352. Section 1 yields

```
30P + d = b + L ≥ 1352 + L
B > 0  ⇒  30P + 3F ≥ 1352 + 2J
```

For example, d at most 1351 guarantees a copy. At d zero this inequality alone gives only 46 and the stronger 142 from Study 850 still applies. Known losses L improve the threshold by the first inequality.

## Suppose there are no copies

Now δ=1540−e table by table, so d=b, m=B and L=0. For any P the total incidence 30P is even, giving m and B the same parity and making F even. Hence when B is positive

```
3F = B+2J ≥ 1352+2J              F ≥ 452
F=452  ⇒  (B,J) ∈ {(1356,0),(1354,1),(1352,2)}
```

The earlier bound began at 432. Ten even values are eliminated, including the critical edge-disjoint decomposition of Study 850. At the new threshold at most two pairs of odd incidences cancel. At J zero each table receives at most one odd term and the triples give edge-disjoint triangles of H. None of these candidates is asserted to be realizable.

When B vanishes we still have d at least 2229. Every nonzero correction has magnitude at least two. Triple counting and the triangle inequality give total absolute triple weight at least 1486. This branch has no H edges and the common cover lemma gives no contradiction.

A lower bound for d cannot be subtracted to obtain a positive lower bound for P. Both surviving branches would have to be eliminated to establish positivity without extra hypotheses.

# 11  Proof scope and reproduction

## Graph inputs and dependencies

Section 1 uses the hexagon count and transport representation of Studies 442, 443, 615 and revised 621. Section 2 uses the matrix identities in 639, 651, 655 and 751 and the asymmetric bound in 779. Study 791 is used only in the all-even branch. Studies 798, 831 and 850 cover triple counts, zero-row injection and the previous threshold. The numbered entries in the repository papers directory link to the sources.

## The machine-checked statement

P851.lean imports only Std. The declarations inverse and grid check rounding and the local table. Given feedback, replication and mixing, masterCap proves the cap 514. The declaration commonSize checks the set sizes, exteriorCover selects tests in the full-image and hyperplane cases and compression eliminates both blocks, and manyRows sums private costs. The declaration noSmall joins these steps and main combines the branches and counts.

SmallData is a hypothesis interface. One must produce local inequalities, set counts and test columns from a graph, then prove that nonempty H after compression forces costly private rows. The geometric arguments, spectral decomposition, kernel and transpose correspondence, and construction from transport tables remain paper proofs here or in earlier work. There is no end-to-end Lean theorem from the definition of a strongly regular graph.

## Reproduction and checks

Unpack proof.zip and run sh replay.sh with Lean 4.19.0 and Python 3. The script check.py enumerates z directly and reports witnesses in relaxations. Its integer optima can improve on the rounded caps without representing actual graphs.

The last readout is tested on 6 and 126 fundamental cycles of the degree-three and degree-seven Moore graphs. There are 16,712 additional tests on alternating blocks of orders three to five. These checks seek errors. They neither construct a degree-57 instance nor replace the proof.
