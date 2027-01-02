# Changing star centres in matching tables

*Study 907   ·   Binary rank, paired endpoints and transpositions*

Zijia Zhang  ·  2027-01-02  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a degree-57 Moore graph of diameter two. Study 906 required at least 793 vertices to cover the aggregate after independent local switches. We exclude every size from 793 through 827. Keeping both possible centres of a single edge in the same matrix gives further information.

```
Every switched cover                 p ≥ 828
Even rooted triples                  E ≥ 50,300
Single 56-cycle triples              S ≤ 95,044,700
```

At the intermediate floor of 46,636 we find one four-vertex path and 845 isolated edges. Covering same-colour nonedges rules out that pattern and yields the stronger bound above.

We also construct a table with 55 even rows and no transposition. It embeds in a partial graph without triangles or squares. Completion and the positivity of the Petersen count remain open.

# 02   The host and the counts

The host has 3,250 vertices, no triangles or squares and one common neighbour for each distinct nonadjacent pair. The 57 neighbours of a root v are branches. Each has 56 neighbours other than v, called children. Adjacency gives a perfect matching between the children of any two branches.

A lap through three matchings permutes 56 children. Origin and direction preserve cycle type. Divide the Q rooted unordered triples by permutation sign into E even and O odd. A single 56-cycle belongs to the latter class.

```
Q = E+O = 95,095,000          S ≤ O
T = 3,250 × 1,596 = 5,187,000
```

A table is a root and a pair of branches, hence a host nonedge. Identify the two label sets by their direct matching. Each third branch defines one row by going through it from one side to the other. There are 55 rows per table and T tables. Each triple enters three tables.

# 03   From pentagon signs to a projection

Let A be host adjacency and J₀ the all-ones matrix. Use binary matrices. Record the parity of the odd row count at the nonedge of each table, putting zero elsewhere, to obtain C. Recording the parity of the even row count gives U.

```
M = I+A+J₀             U = M+C
C = AC+CA              M² = M
AM = MA = 0            rank M = 1,520
```

The mark identity is from Study 905 §§4–12. The five tables at a pentagon jointly determine the exterior turn sign. For the projection and its rank see Study 906 §5. Two-step walk counts give A³=A. The reduced characteristic polynomial has zero of multiplicity 1,520 and the image of M is the kernel of A.

At each root the three U bits on a triple sum to one precisely for an even permutation. Call the graph of these bits at one root its local graph.

# 04   Independent switching and stars

At each root choose any subset of branches and toggle the pairs across its cut. Each triple changes on zero or two pairs, preserving the even triples. Record the subsets as rows of D. Aggregate the switched graphs on the original vertex labels to obtain W.

```
W = U+AD+DᵀA          MWM = M
```

The second identity follows from MCM=0 and §3. Different roots use disjoint host nonedge positions.

Partition the edges of W into m stars. Column i of X is the unit vector of its centre and the corresponding column of Y indicates its leaves. Repeated centres and empty stars are allowed. Let V concatenate X,Y and let B exchange the two halves.

```
W = XYᵀ+YXᵀ = VBVᵀ
F = VᵀM          G = MVB          GF = M
```

# 05   Keeping both choices of centre

The identities FM=F and MG=G make FG a projection. The two products factor through one another, so FG has the rank of GF. The complementary projection I+FG has rank 2m−1,520. Multiplying by B on the right preserves rank and gives

```
R = (I+FG)B = B+VᵀMV
rank R = 2m−1,520
```

Both columns of a single-edge star are unit vectors. Reversing its centre simply exchanges the two columns. The pairing B stays fixed and the corresponding rows and columns of R are exchanged. Arbitrarily many such reversals can be made independently.

Keeping one endpoint per edge makes the restriction of B zero. Keeping both leaves a one on the pair. These extra pairs form a matching and are nonedges of the host.

# 06   A common bound for two restrictions

Select x unit columns of V representing distinct host vertices. Let D₀ be the vertex set, H₀ its induced host graph and F₀ the possibly empty matching left by B on the selected indices. By §5 the corresponding principal submatrix of R is

```
J₀[D₀] + I + A(H₀) + A(F₀)
```

Write N=I+A(H₀)+A(F₀). Since the all-ones term has rank at most one,

```
1,519 + rank N ≤ 2m
```

Using only distinct centre columns gives empty F₀. This will exclude small vertex covers. Using both ends of disjoint single edges gives many more vertices but requires retaining F₀.

Below, e=0 denotes no added matching and e=1 allows such a matching. Degrees always refer to H₀.

# 07   A column order tests rank

Give columns of N independent uniform scores in [0,1], smallest first. Each row selects its first nonzero column. If k distinct columns are selected, take one witnessing row for each. Sorting by leading column gives a triangular submatrix, so rank is at least k.

Fix a vertex i of degree a with score 1−q. Every other vertex follows it with probability q. Ignore the extra matching initially. A neighbour j witnesses i exactly if j and all its neighbours other than i follow i.

The two competitor sets below are disjoint. Overlap would give a triangle or square.

# 08   Several witnesses at one column

Fix i and q. Write bⱼ for the degree of neighbour j. Each row in §7 has bⱼ competitors. They exclude i and the sets for different neighbours are disjoint. Conditional on q, the witness events are independent.

For a>0 the probability of at least one witness is

```
P(q) = 1−∏ⱼ(1−q^bⱼ)
     ≥ (1/a) Σⱼ [1−(1−q^bⱼ)^a]
```

The last step applies the arithmetic and geometric mean inequality to the a numbers (1−q^bⱼ)^a. This form requires only the two degrees at each edge.

Column i can also win its own row. There are at most a+e competitors there, giving probability at least 1/(a+1+e) under the uniform order. We use a convex combination of the two lower bounds because the events may overlap.

# 09   Survival after restoring the matching

Take e=1. Ignore the extra matching first. Choose uniformly among successful neighbour witnesses, choosing none if there are none. Fix candidate j with added mate z. A row with no mate always survives.

The mate z differs from i and is outside the original competitor set of j. Freeze all scores except its own. If j is unsuccessful its contribution is zero. Otherwise compare z before and after i. Moving z from before to after can create at most one other witness since the competitor sets are disjoint.

If the two witness counts are k and l, then 1≤k≤l≤k+1≤2k. The probability of selecting j and having it survive, divided by its original selection probability, is

```
(q/l) / ((1−q)/k + q/l) ≥ q/(2−q)
```

Average separately for each j and sum the mutually exclusive selections. Even with dependencies among the added pairs, the probability of a surviving witness is at least P(q)q/(2−q).

# 10   Exact fractions for the probabilities

Use a polynomial below the survival factor in §9. For 0≤q≤1,

```
w(q) = 4q−4q²+2q³−1
q/(2−q) − w(q) = 2(1−q)⁴/(2−q) ≥ 0
```

First multiply the nonnegative average lower bound in §8 by the actual factor. Then decrease the factor to w(q). This order works even where w(q) is negative.

Define Bᵣ=∏ᵢ bi/(bi+r) for i from 1 to a, where bi is b times i. Integration by parts gives

```
∫₀¹ q^(r−1) [1−(1−q^b)^a] dq = (1−Bᵣ)/r
```

Indeed substitute y=q^b in the subtracted integral. Reducing the power of (1−y) successively introduces one factor bi/(bi+r) at a time. Weighting by one or by w(q) gives the following bounds per summand.

```
f₀(a,b) = 1−B₁
f₁(a,b) = 1/6+B₁−2B₂+4B₃/3−B₄/2
```

# 11   Two finite numerical certificates

Use units of one millionth. Set λₐ to the integers below in degree order a=1 through 16, then to 1,000 for all higher degrees. The index e records whether a matching is allowed.

```
e=0   0 0 0 0 0 121 259 378
      483 1000 960 970 978 985 990 995
e=1   0 0 0 0 0 0 0 0
      26 122 207 283 353 418 806 956
```

For a vertex of degree a and a neighbour of degree b give their oriented incidence the score

```
p(a,b) = ⌊(1000/a) [(1000−λₐ)/(a+1+e)+λₐ fₑ(a,b)]⌋
```

Its sum over all neighbours is at most a million times the chance of selecting this column. At an isolated vertex use K from the next page, below the guarantee from its own row. The weights were selected by numerical search. The proof requires only the stated integers and rational comparisons, without any optimality assumption.

# 12   From scores to rank

Use the parameters below and set β=g(t−1) and D(a)=⌈K/a⌉+β.

```
e       K        g      t       β
0     111800    425    27    11050
1      37950    115    51     5750
```

For all 1,653 pairs 1≤b≤a≤57 in each mode, check

```
p(a,b)+p(b,a)+g(a+b) ≥ D(a)+D(b)
```

The minimum slacks are 5 and 2 respectively. Cert.lean evaluates products and check.py integrates the binomial expansion independently.

Sum over undirected edges. Let h=Σd be the internal directed edge count and v=Σd² the sum of squared degrees. Each vertex of degree d>0 contributes dD(d)≥K+βd. An isolate contributes K directly. By §7 the mean number of selected columns cannot exceed rank. Thus

```
10⁶ rank N + gv ≥ Kx + βh
```

# 13   Eliminating the degree terms

For each host vertex let r count neighbours inside the selected set. Two-step walks give Σr²=56x+x²−h. Outside the set we have Σr=57x−h. Apply (2r−t)²≥0 only outside to obtain

```
4v ≤ 4(56x+x²−h)−4t(57x−h)+t²(3250−x)
```

Substitution into §12 cancels h exactly. The following values use rational arithmetic.

```
10⁶ rank N ≥ Kx−g[(56+x−57t)x+t²(3250−x)/4]
```

```
e      x       rank bound          ceiling
0     827      135.34970625       136
1    1612      168.3736275        169
1    1680      172.5905625        173
1    1688      173.0167525        174
```

Enlarge any cover of size at most 827 to 827, assigning every edge to one cover vertex. Using the centre columns in §6 gives 1,519+136≤1,654, impossible. Thus every cover has at least 828 distinct vertices.

# 14   Assigning even triples to stars

Minimize the edge count at each root separately. Write q for the minimum and u for the local even triple count. By Study 906 §12 a one-vertex switch bounds the maximum degree by 28. Considering switches isolating each vertex gives u≥19q.

If q≥307 use all but one vertex as centres. Reserve all 56 stars, including any empty ones. Here u≥5,833>104×56.

If q≤306 repeatedly erase the edges of a current maximum-degree vertex, retaining the vertex. Let d be its degree and b the number of edges between its neighbours and remaining nonneighbours, excluding the centre. Break ties by minimizing b. The decrease Δ in even triples satisfies

```
Δ = d(56−d)−2b          b ≤ min(d(d−1),306−d)
```

At d=1 we have Δ=55. For 2≤d≤17 use Δ≥d(58−3d)≥104. For 18≤d≤28 use Δ≥d(58−d)−612≥108. Reserve every star with d≥2.

# 15   Why the tie matters

With just one reserved star, it is the first sparse deletion at its root and leaves a matching. Cost 104 requires d=2 and b=2. Each neighbour sends an edge out. The outer ends differ because the remainder is a matching. Thus the component is a five-vertex path.

The middle has b=2 and the two degree-two vertices nearer the ends have b=1. The rule in §14 never takes the middle first. A sole reserved star therefore costs at least 106.

Orange marks the first centre. The two choices give different numbers of stars.

# 16   Combining single edges across roots

Let n be the original number of stars and r the number reserved across all roots. Summing gives

```
E ≥ 55n+49r
r=0   ⇒   E=55n
r=1   ⇒   E≥55n+51
```

The other n−r stars are single edges. Combine two intersecting single edges into one two-edge star and set it aside. Even when their roots differ this is a valid decomposition of W. Repeat until the remaining single edges are disjoint.

After c combinations there are m=n−c stars. The remaining single edges have s endpoints, where

```
s = 2(n−r−2c) = 4m−2(n+r)
```

All centres together cover W, so m≥828. The remaining single edges supply s distinct unit columns with their original pairings preserved. Any x≤s of these columns admit the second estimate of §13.

# 17   Three successive bounds on the star count

It suffices to consider E≤46,636. Since m≤n, §16 gives 49(n+r)+6m≤46,636. Start with m≥828 to bound n+r from above and s from below. Whenever s≥x, §§6 and 13 give 2m≥1,519+rank N. Apply this three times.

```
known m≥   n+r≤    choose x    rank≥     new m≥
  828       850       1612       169        844
  844       848       1680       173        846
  846       848       1688       174        847
```

The last rank estimate exceeds 173 by only about 0.017. Rounding down would lose a centre.

Thus n≥847. If n≥848 then E≥46,640. At n=847 and r=0 we would have the odd value 46,585, contrary to Study 906 §14. For r≥2 we get E≥46,683. This leaves r=1, giving E≥46,636.

# 18   The equality pattern

If E=46,636 the three steps force

```
m = n = 847          r = 1          s = 1,692
```

No two initial single-edge stars intersect, since otherwise §16 would combine at least one pair. The sole reserved star costs 106. The estimate in §14 is at least 119 for 3≤d≤17 and at least 108 for larger d. Hence d=2 and b=1.

The remainder is a matching. Exactly one neighbour continues to a third vertex and the two neighbours cannot be joined. This component is a four-vertex path, using two stars. The remaining nontrivial local components are 845 single edges.

Either internal vertex of the path minimizes b. The two choices leave opposite end edges. If any path vertex belonged to another single edge, one choice would allow a combination. Thus the path is also disjoint from all other edges on the original vertex labels. Its union with them has support 1,694. We next exclude this pattern using host nonedges.

# 19   Same-colour nonedges require witnesses

Allow any switch. Write Q₀ for the number of edges of W. Select k pairwise disjoint edges. Put B₀=I+A, so neighbourhoods here include their centres. Over the binary field let x=B₀W1 with 1 the all-ones column.

Symmetry and zero diagonal give 1ᵀW1=0. Substitute M=B₀+J₀ into MWM=M to obtain

```
B₀WB₀ = M+x1ᵀ+1xᵀ
```

Colour by the bits of x. Every ordered nonedge i,j of the same colour has an odd number of witnesses, directed W edges from the closed neighbourhood of i to that of j. Count ordered pairs over the integers from now on.

Let σ be the sign vector of the colouring, reversed if necessary so that δ=Σσ≥0. Put y=B₀σ and w=σᵀAσ. The number F of ordered same-colour nonedges satisfies

```
2F = 3250²+δ²−59×3250−w
```

Subtract the diagonal and the same-colour directed adjacencies from all ordered same-colour pairs.

# 20   Squares at the paired endpoints

Each undirected W edge uv contributes 58²+yᵤyᵥ same-colour witnesses over both orientations. This includes repetitions and unwanted pairs. On the k chosen edges use 2yᵤyᵥ≤yᵤ²+yᵥ². Charge every other edge at most 2×58².

Let Z sum y² on vertices unused by the chosen edges. The walk identity gives B₀²=57I+A+J₀, so

```
2F ≤ 6728(2Q₀−k)+Σy²−Z
Σy² = 57×3250+δ²+w
6728(2Q₀−k) ≥ 3250²−116×3250−2w+Z
```

Using w≤57×3250 and Z≥0 gives at least 9,815,000 on the right. Every switch and every such matching therefore satisfy

```
2Q₀−k ≥ 1,459
```

The graph in §18 has 848 edges. Take the two end edges of the path and the 845 isolated edges. This gives k=847 and a left side of only 849, excluding equality at 46,636.

# 21   Compensation for colour imbalance

The squared norm of (A−7I)σ is 105×3250+δ²−15w. Its coordinate sum is 50δ. Cauchy gives

```
65w ≤ 455×3250+δ²
```

The coordinates of y sum to 58δ. The paired vertices contribute at most 116k. Sum (yᵢ−2)²≥0 on the remaining vertices to get

```
Z ≥ 4(58δ−116k)−4×3250
```

For k≤914 the right side of the last inequality involving Z in §20 is at least

```
10,140,000 − 2δ²/65 + Z
```

For δ≤1900 use Z≥0. For δ≥1900 use the linear estimate above and δ²≤5150δ−1900×3250, since δ≤3250. Both bounds strictly exceed 1490×6728. Thus

```
k ≤ 914    ⇒    2Q₀−k ≥ 1,491
```

# 22   Choosing the local stars again

Return to the minimum representatives and restart the decomposition independently. At one root write q,n,r,u for its edges, stars, reserved stars and even triples.

For q≤360 repeatedly erase the edges at a vertex of maximum degree. Reserve each star of degree at least two. Count a remaining matching as single edges. Always r≤n≤min(q,56).

For 361≤q≤391 take an independent set of four. Its complement covers all edges with 53 centres. Such a set exists because the vertices earlier than all their neighbours in a random order form an independent set of expected size

```
Σ 1/(d+1) ≥ 57²/(2q+57) > 3
```

For q≥392 take a cover of size 56. Reserve all stars in both dense cases, allowing empty stars. From u≥19q we have

```
q≥361   ⇒   u ≥ 55n+47r+1453
```

# 23   Verifiable deletion costs

For q≤360 use (b,c)=(0,47) or (6,2). Put G(0) through G(28) equal to zero. For 29≤q≤360 take the minimum over 2≤d≤28 with j=q−d.

```
h = d(56−d)−2 min(j,d(d−1))
G(q) = min [G(j)+h−55−b(2d−1)−c]
```

Here h bounds the drop in §14 from below. More than 28 edges force degree at least two. Both arrays are nonnegative. The second is at least 29 from 29 to 358 and ends in 27 and 8. For q≤28 with a reserved star, the first step after charging 55+b(2d−1)+c leaves at least 2 and 29 respectively.

Summing the steps with 55 per single edge gives

```
u ≥ 55n+47r
u ≥ 43n+12q+8r+fee
```

The fee is zero if r=0. Otherwise it is 29 for q≤358 and 8 above. Bounds.lean checks the inequalities needed from both arrays. The checker recomputes the minima from scratch.

# 24   Aggregation and pairing

Now n,r are totals over all roots. Put Q₀=Σq and E=Σu. Write D₀ for the number of dense roots and f for roots with a reserved star. Of these f roots let t have at most 358 edges. By the last two sections,

```
E ≥ 55n+47r+1453D₀       r ≥ 53D₀
r ≤ 56f            Q₀ ≥ n+303(f−t)
```

The last bound uses at least 359 edges and at most 56 stars at every contributing root outside t. When D₀=0 we also have

```
E ≥ 43n+12Q₀+8r+8f+21t
```

Regroup intersecting single edges as in §16. This gives m≥828 stars and k remaining disjoint edges with s endpoints.

```
k = 2m−n−r        s=2k
```

Assume E<50,300. Then k≤n≤914. Section 21 gives 2Q₀≥1491+k. Substitution when D₀=0 yields

```
E ≥ 49m+8946+37(n−m)+2r+8f+21t
```

# 25   Seven tests on the same matrix

Continue with E<50,300. From 55n+47r≤50,299 and m≤n,

```
s ≥ 2m−2⌊(50,299−55m)/47⌋
```

Take any x of the s endpoints in §§6 and 13. Each row assumes s≥x. The last column uses 2m≥1519+rank N.

```
x       rank ≥     m ≥
1454      155       837
1494      159       839
1500      160       840
1522      162       841
1544      164       842
1568      166       843
1594      168       844
```

Substitute m≥828,837,839 successively in the first formula. The first three rows apply in order, giving m≥840. Read the last four rows backwards. For m equal to 840,841,842,843 the even number s is at most 1520,1542,1566,1592 respectively. Put z=n−m to obtain

```
m       840   841   842   843
z+r ≥    80    70    59    47
```

# 26   Excluding every value below 50,300

With a dense root, m≥843 gives E≥55×843+47×53+1453=50,309 by §24. For 840,841,842 use E≥55m+47(z+r)+1453 and the last table in §25. All exceed 50,299.

Now D₀=0. The last inequality in §24 rules out m≥844. For 842 and 843 use 37z+2r≥2(z+r) and the table to reach 50,300. For 841 we obtain E≥50,295+35z+8f, and z+r≥70 makes z or f positive. Only m=840 remains, giving

```
E ≥ 50,266+35z+8f+21t
```

Thus z=0 and r≥80, forcing f≥2. If t=0 then Q₀≥840+606=1446, contradicting the inequality with 12Q₀ in §24. If t≥1 then E≥50,266+16+21=50,303, also impossible. Therefore

```
E ≥ 50,300
```

This is a necessary lower bound. Attainment is open.

# 27   A full even table without transpositions

Test one table at its actual size. Labels are (i,y) with i a three-bit integer and y taken modulo seven. Row names are the same pairs (a,t) except (0,0). Put j=i XOR a. The action is

```
(i,y)  →  (j,y+t)         if i≤j
(i,y)  →  (j,y+1−t)       if i>j
```

For a directed nonloop arc the first coordinates determine a and the second-coordinate difference determines t. Each row is a permutation. Hence the 55 rows partition all 3,080 arcs.

When a=0 the six nonzero translations have eight 7-cycles each. For nonzero a, two steps restore the first coordinate and add one to the second. Odd steps cannot restore the first coordinate. The period is exactly 14 and each of the other 49 rows has four 14-cycles.

Every row has an even number of cycles, so all permutations are even. There are no transpositions.

# 28   What the partial graph supplies

Build a root, its 57 branches and 56 children per branch. Match two branches A,B by equal labels. Each other branch C represents one row. Its child x joins x in A and the row image C(x) in B. Leave the remaining pairs of branches unmatched.

The tree and matching uniqueness exclude short cycles through the root or a branch. A triangle on children requires a fixed point. A square on children uses four different branches and hence A,C,B,D, giving two owners of one arc. Both are impossible.

```
Vertices                         3,250
Vertices with degree 57            170
Vertices with degree 3           3,080
Missing branch pair matchings    1,485
```

Reversing the arcs at each label gives three transpositions and seven 7-cycles in every turn. These transpositions act on 55 row names. The ones forcing Petersen in the argument act on 56 labels within a row. The distinction matters.

# 29   A direct transposition test

In each even rooted triple choose one longest cycle. Let D count all labels of these triples lying outside their chosen longest cycle. Count each triple once. Let P count Petersen copies by vertex set.

A fixed-point-free even row on 56 letters has at least two cycles. If there is no transposition, at least three labels lie outside a longest cycle. If there is a transposition then at least two labels lie outside. Adding the number f of transpositions again gives at least three.

The sum of f over all triples is 10P. A transposition together with the root and the three branches gives a Petersen copy, with ten roots per copy, as in Study 904 §2. Hence

```
D + 10P ≥ 3E ≥ 150,900
```

A proof that D<150,900 would imply P≥1. Section 27 shows that even the maximum of 55 even rows in one table does not suffice. Constraints linking different tables are still needed.

# 30   Combining the track estimates

As in Studies 903–904, H sums the highest frequency of a reversing branch on each open track. L counts positions on turn cycles of length at least three with all five origins. By §26 and the aggregate estimate of Study 905,

```
S ≤ O ≤ 95,044,700
J ≤ 15,687,857,256
```

J counts single rows over the five tables of all odd pentagons with repetitions. Study 906 §21 gives 55U₀≤111E and J+165E≤3025T+54U₀. Both E and the unmarked count U₀ are even. At the floor use U₀≤101,514. For E≥50,302 the real bound suffices.

Divide 9H+15L+360P≥333Q−27S of Study 904 by three and add H+2L+60P≥3,575,572,000 from Study 903. Then

```
4H+7L+180P ≥ 13,275,714,700
```

The same combination with the previous cap on S gives 13,275,654,544. The net gain from this study in that combination is 60,156.

# 31   Independent checks

The checker integrates the binomial expansion and compares each value with the product formula of §10. It counts wins per column over 161,280 column orders on 32 small matrices. A further 48 paired factorizations are checked on the Petersen and Hoffman–Singleton graphs.

Enumerating all 32,768 simple graphs on six named vertices with 51 isolates gives 120 examples with a single reserved star and surcharge 49 when ties use the smallest index. All are five-vertex paths with isolates. With the minimum crossing rule, surcharge 49 disappears. All 360 examples with a sole reserved star and surcharge 51 agree with the four-vertex path description.

Finally the checker computes every cycle partition of the rows and turns of §27 and tests triangle and square exclusion on the 3,250-vertex partial graph. The checker also recomputes the costs, colour identities on both small graphs and the integer exclusion in §26. The small examples, finite certificates and partial graph serve distinct checks. None exhausts candidate Moore graphs.

# 32   Verification scope and next question

Six Lean files contribute 67 new theorem reports, giving 280 with the dependencies from Studies 903–906. The checks include both exact numerical certificates, degree cancellation, the complementary rank bound, paired restrictions, colour inequalities, deletion charges, aggregate inequalities and periods of the local construction.

Several inputs are written proofs. In particular the probabilistic passage from random orders to mean scores in §§7–11 enters Lean as Test.average. Colour coverage and moment inputs, matrix and rank laws, construction of the records from the host, the geometric basis for the tie rule and identification of the path are not formalized end to end from the host axioms. See README.md.

Each same-colour nonedge with at least three witnesses wastes at least two units of coverage. Quantifying these repetitions may improve the bound. Joint completion of tables such as §27 with the remaining matchings is a separate test for transpositions.

Neither positivity of P nor existence of the degree-57 Moore graph is settled.
