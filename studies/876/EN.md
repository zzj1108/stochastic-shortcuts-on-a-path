# Three switches on two adjacent bases

*Study 876   ·   Pentagon orbits in a degree-57 Moore graph*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Let G be a hypothetical Moore graph of degree 57 and diameter two. Starting from a three-cycle on a pentagon, can we reach a transposition on another pentagon within the same flip component? Study 875 gave a sufficient condition on three consecutive edges. We reduce this to two adjacent edges and allow higher weights.

## Adjacent-edge theorem

If both weights are at most 35 in this component, one of these two edges can serve as a fixed base for a visit within three switches. An open component carrying exactly three labels on every pentagon it uses has at least 1,430 states.

## Global count

Write I for the number of component–edge incidences and P for the number of Petersen copies. We prove

```
2,400 I ≤ 1,233,808,867,200 + 36,456 P.
```

This gives a sufficient condition for positivity of P. Whether the threshold must be reached remains open.

# 02   Flip components and pentagons

G has 3,250 vertices, 92,625 edges, no triangles or quadrangles and a unique common neighbour μ for distinct nonadjacent points. Add to a hexagon the common neighbours of its three opposite pairs. This gives a nine-point state Q. Its three new vertices are tips. A flip replaces one tip by the common neighbour of the other two.

We use Study 872, Sections 2–4 and 10–13. Each Petersen copy yields a closed component with ten states. All remaining components are open. The support is the union of the vertices and edges of all states in the component. I counts each support edge once per component.

Each vertex of a pentagon H has 55 neighbours outside H, called labels. Consecutive groups in star order are perfectly matched by host edges. One lap defines a permutation. H with four consecutive labels gives a state. Sliding the window one place is a flip, so each permutation orbit has a component K, also called its colour.

Fixed points correspond to Petersen copies containing H. Three-cycles and transpositions below are permutation orbits. The host has no triangles.

# 03   Coordinates and switches at one base

Fix the base xy. The neighbours of x other than y are rows, those of y other than x columns. Cell p(i,a) is the common neighbour of i and a and represents the pentagon x,i,p(i,a),a,y. Each pair of rows and each pair of columns is perfectly matched.

Both ends of a grid edge, x,y, the two rows, the two columns and either point of the other diagonal give states of one colour. Let w count undirected grid edges of colour K. Call an orientation a dart. R advances columns on a row pair, S advances rows on a column pair and L reverses. Compose from right to left.

```
(i,j,a,b)   :   p(i,a) → p(j,b)       T = R S L
```

By Study 873, Sections 3–5 and Study 875, Sections 4–5, T acts by one lap on label j. The cell degree d in K counts its labels on H, independently of the base. Choose any dart of the current orbit and apply SL to switch to (i,b) or RL to switch to (j,a). This counts as one switch.

Fix a starting three-cycle. A base misses if no transposition on a different pentagon is reached in at most three switches. This distance allows multiple flips.

# 04   A simple graph within a row

Work with an open colour. Active cells have positive d, necessarily at least two. In row i record each outgoing dart (i,j,a,b) as an arc from a to b. Column matching prevents repetition and supplies the reverse arc in the row. These arcs define a simple undirected graph of cell degrees d.

The link weight between rows counts their K edges. It sums permutation cycle lengths, so is at least three when positive and at most the number of common active columns. A two-cycle gives both diagonals of a rectangle and closes the flip. The row total s sums its link weights, equally its cell degrees. Columns obey the same rules.

Totals are even, and an active row has at least three cells. Call a row rich if at least four cells carry orbits of length at least three. With k active cells in the row we have

```
Σ s = 2w      s ≥ 6  (active)      s ≥ 2k + 4  (rich).
```

# 05   Five lines within two steps

Assume a miss. Let X and Y be rows and columns seen within two switches, including the start. From a long orbit a switch can reach at least three other columns in its row and three other rows in its column by the two matching injections. On returning to the start we may still use the original three-cycle.

Thus at least four lines in each direction are seen within one switch. A further step from any line seen within two shows it is rich. If X and Y both had size four, choose an orbit reached within one step at each of the four cells of the starting row. Their target rows and columns all stay in these sets.

Each cell uses exactly the other three rows and columns. Each target row defines a permutation of the four columns without fixed points or transpositions, hence a four-cycle. Their arcs are disjoint. Only the inverse of (0123) is disjoint from it, the obstruction of Study 875, Section 7.

After transposing if necessary, choose five rich rows including at least four seen within one step, called near rows. Thus w is at least 30.

# 06   A restriction on near rows

A rich row of total 14 has exactly five cells since four have degree sum at most twelve. At total 16 with six cells the inequality of Section 4 is also tight. The profiles are

```
14     3  3  3  3  2
16     3  3  3  3  2  2
```

In a near row the long orbit reached by time one must be the unique triple of a degree-three cell. If adjacent to a degree-two cell it gives a visit in one more switch. Otherwise its neighbours are the other three high cells, all reached by time two.

Each low cell has two different neighbours and at most one other low neighbour. We can reach its transposition by time three. It cannot be the starting cell. Thus 14 is impossible on a near row, and 16 allows at most five cells. The figure distinguishes a high neighbour from the optional second low cell.

# 07   Exactly five active rows

Assume w at most 35. Call a rich row tight at total 12. Its four degree-three cells exhaust it. Three links would require three four-cycles, excluded in Section 5. Two links cost at most eight, so there are four links of weight three.

First suppose there are exactly five rows. Four tight rows force all ten links to weigh three, so w equals 30. With exactly three tight rows the remaining two have the same total 9+t, where t is their mutual weight. By Section 4

```
2t + 4 ≤ 9 + t       9 + t ≤ 14.
```

Both totals must be 14 and at least one row is near, a contradiction. With at least three loose rows only one may have total 14 and the rest cost at least 16. The budget of 70 leaves only

```
12, 12, 14, 16, 16.
```

After removing six from each loose row for the tight neighbours, the residuals are 8,10,10. The two rows of total 16 therefore share a link of weight six. Both need at least six cells, contrary to Section 6.

# 08   A sixth row and the transpose

An extra row costs at least six, so there is at most one. Let its total be r. The five rich rows cost at most 64, at most one with 14. At least four are tight. Let e be the fifth total and t its link weight to the extra row. Let m,n count their links to the four tight rows, for the extra and fifth row respectively.

```
r = 3m + t       e = 3n + t       r + e ≤ 22
t = 0  or  3 ≤ t ≤ r/2.
```

For r equal to six, t is zero or three, forcing e to be twelve. For eight, t is zero, three or four, all wrong modulo three. For ten, e is twelve and the residues disagree.

This leaves five tight rows and one of total six with exactly three degree-two cells. An active column has at most one low cell, hence a high cell, and therefore at least four cells. Its high count is even by parity and at most five, so equals four.

The twenty high cells fill five columns. Three columns have an extra low cell and total 14. At least four are near, impossible. Thus a miss implies

```
w = 30   or   w ≥ 36.
```

# 09   Parity at thirty

At a miss of weight 30, five tight rows exhaust sixty darts. Each active column has an even number of high cells between four and five, giving five columns of four cells. Number both sides with the five holes on the diagonal. Each pair of rows uses a three-cycle on its three common active columns.

Take distinct i,j,a,b,c and ask if (i,a) goes to (j,b) in K. Cycling a,b,c preserves the answer, swapping a,b reverses it and swapping i,j also reverses it by inversion. At fixed i,a,b exactly one of the two target rows j,c occurs since all directed arcs between the four columns are present.

These swaps generate the symmetric group. After relabelling if necessary we recover the rule of Study 875, Section 9.

```
(i,a) → (j,b) in K    ⇔    (i,j,a,b,c) even.
```

The rule prescribes edges of this colour. Other colours may be present. The next argument uses uniqueness of the host matchings to control them.

# 10   The missing cell after changing base

Suppose the adjacent base xi also misses at weight 30. Since H has this colour on both bases, i is active at xy. Use x as row end of xi. Each link from i to j gives the claw y,i,j at x. Hence the five rows at xi are y and the four other j.

Look at the new column p(i,a). Row y has cell a, the old column vertex. For every j different from i,a the old match from p(i,a) to p(j,b) identifies p(j,b) as the new cell in row j. It and a are active in K.

Indeed the children a, p(i,a), p(j,b), b, p(i,b) slide along the old claw. With i as base branch the two children a and p(j,b) lie in rows y and j on the same claw orbit. All four places are used. Row a must be empty. The figure takes (i,j,a,b,c) odd.

# 11   Two flips force an edge

Take an odd tuple (i,j,a,b,c). Parity gives successive steps from a to c to b on the map from i to j. Put p=p(i,a) and q=p(j,b). As in Study 873, Section 6, start with the following five children and flip out tips y and c in turn.

```
p, p(j,c), c, p(i,c), q
t = μ(p,q)       z = μ(x,t)
```

The resulting core is x,i,p,t,q,j with tips z, p(j,c), p(i,c). Hence t is active at row z and column p on xi. Here z differs from i,j and from y, since y would close the first flip.

Thus z is among a,b,c. Also t is a cell of row z on xy, since adjacency to y gives the quadrangle x,z,t,y. Section 10 excludes a. In row c the only match of p is p(c,b), in the same column as q, hence not adjacent to q. So z is b, where p matches p(b,j). Since t meets q the host must contain the edge

```
Z(jb)    :    p(j,b) — p(b,j).
```

# 12   Two forced edges conflict

An even relabelling puts i at 0. Two odd tuples force the swap edges Z(12) and Z(34), respectively.

```
(0,1,3,2,4)       (0,3,1,4,2)
```

The even tuples (1,4,2,3,0) and (3,2,4,1,0) supply two further edges. Thus p(1,2) and p(3,4) have two distinct common neighbours p(2,1) and p(4,3), violating the quadrangle restriction. Dashed edges are forced.

Together with Section 8, two adjacent weights at most 35 force a visit on one of the two bases. If all five bases miss, at most two weights are 30 and these cannot be adjacent. All others are at least 36. Other orbits of H are unrestricted.

# 13   Inputs at small weights

We will score each open label on a pentagon using the weights of its component throughout. By Study 874, Sections 5–13 and Study 875, Sections 15–18, all positive weights below 20 are in the following table. Call these edges light and all others heavy.

```
w       shape       periods       next at long end
12      3 × 4        3,4               12 or ≥24
15      3 × 5        3,5                  ≥25
18      3 × 6        3,6                  ≥24
```

Light tables advance both coordinates by one. Each cell has two labels. The long end x sees three rows and the short end A sees k columns. Claw periods are k and three, respectively. Adjacent light edges must agree on the shared claw period.

More explicitly, if xA is light with the other three branches B,C,D at the long end, the last column applies simultaneously to xB, xC and xD. It refers to the same colour without assuming that these four branches exhaust the support neighbours of x.

# 14   At most two twelves per pentagon

Let xA weigh 12 and write H as x,A,Aᵢ,Bᵢ,B. Study 874, Sections 8–10 gives the structure on four branches at x. Matches from A preserve labels, while B to C, C to D and D to B each add one modulo four. The fourth claw BCD also has this colour.

Study 874, Section 9 uses the two far pairs Bᵢ with Dᵢ₊₁ and Bᵢ with Cᵢ₋₁ at A. Two flips for each require two new rows at the A end of AAᵢ in addition to x and the two adjacent indices. A shared new row gives a quadrangle through Bᵢ.

Only the four branches and their orbits are needed. Rebase at B and relabel. The four claws still give a full three-by-four subtable. Even if xB has additional edges the same argument gives at least five rows at B for BBᵢ. Neither AAᵢ nor BBᵢ can weigh 12.

Count from a twelve toward its long end. Offsets −1 and +2 cannot be twelves. Three would occupy 0,1,3. Either orientation at 3 excludes 0 or 1.

# 15   Allocating points

On each base of each pentagon score each open label. Its d counts all labels of its component on that pentagon. We seek at least 2,400 points per open component–edge incidence. Start with the fixed scores.

```
w                           d = 2       d ≥ 3
12, 15, 18               100,80,70        —
20  cyclic                   60           —
20  complete link            75          50
21                           58           —
22, 23                       58          50
24                           50          50
30  all active d = 3          —          40
≥36                          34          34
```

There are 2w labels across the cells. The complete-link table at 20 has a complete graph on four vertices on both sides, with eight cells each of degrees two and three. At weights 22 and 23 at least 13 and 7 cells respectively have degree two. These inputs from Study 875, Sections 16–19 give

```
16 × 75 + 24 × 50 = 2,400
44 × 50 + 16 × 13 = 2,408
46 × 50 + 16 × 7  = 2,412.
```

For the other lines simply multiply by 2w. We still need the unlisted tables at weights 25 through 35.

# 16   Capacity at each end

On the remaining tables mark each label of this colour on H at an endpoint if the neighbouring edge on H weighs 15 or 18 and meets the base at its long end. Count the two ends separately. A marked cell necessarily has d equal to two.

Fix end x of the receiving edge xy. A grid edge joins (i,a) to (j,b) and contributes one label on each of two pentagons. If the first is marked then xi is light with long end x and partners including y and j. Thus xj weighs at least 24 by Section 13. The second label cannot be marked.

Conversely each contributing xi has an entire row y in its own three-by-k table. The k cells give two labels each and the same 2k records after rebasing at xy. If u,v count contributing edges of weight 15 and 18 at this end, respectively, then

```
10u + 12v ≤ w.
```

In particular below 30 there are at most two sources at either end. The inequality applies separately, so a grid edge may contribute once at each end.

# 17   Paying the receiving edge

On the remaining tables from 25 to 35 give 50 points per label at degree at least three. At degree two let a,b be the mark counts from weights 15 and 18. Use

```
q = 58 − 12a − 2b       a + b ≤ 2.
```

First take 25 through 29. With no mark from 15 we lose at most 4w and retain at least 96w. Otherwise there are at least 25 active cells. Indeed the two original claw orbits of Study 874, Sections 11–13 use three rows of five cells on the receiving table. Two external meetings in distinct rows per column give ten more cells.

At most 3(2w−50) labels are at high cells since d ≤ 3(d−2) there. At most 240 points are deducted at each end. The floor is

```
116w − 8 × 3(2w−50) − 480 = 68w + 720 ≥ 2,420.
```

For the remaining tables at 30 through 35 each label gets at least 50 less eight per mark. At most 2w marks in total leave at least 84w points, as required.

# 18   Five edges of a transposition label

Fix a label in a transposition. Each light edge switches short and long and adjacent light periods agree. Odd length forces a heavy edge. A score of 75 requires heavy neighbours on both sides. The corresponding complete-link row has three partners. The same claws give three partners after rebasing, whereas a light table permits only two.

A cyclic four-by-five table scoring 60 also cannot touch a light. It has no period three and weighs too little for a long contact. Hence a heavy next to a light earns at most 58.

If 75 occurs, at most two lights are possible. With two, the three heavies must be consecutive and only one can score 75. With one light both its neighbours score at most 58. With none just add.

```
2 × 100 + 75 + 2 × 58 = 391
100 + 2 × 75 + 2 × 58 = 366
5 × 75 = 375.
```

Now exclude 75. At least three heavies give a total of at most 380.

# 19   One or two heavy edges

With two heavies and at most one twelve we get at most 100+160+120. Two twelves and an eighteen give at most 390. If the third light is a fifteen, one heavy touches its long end, weighs at least 25 and has degree two at this cell. That heavy earns at most 46, giving at most 386.

Now there is just one heavy. Each fifteen or eighteen requires one of its endpoints for a long contact, so at most two occur. By Section 14 there are exactly two twelves and two fifteens or eighteens. Denote the latter counts by a,b.

At 24 only two eighteens fit and the sum is at most 390. At weight at least 36 the sum is at most 394. Otherwise apply the two deductions of Section 17. The all-three table at thirty cannot occur since this pentagon has degree two in the colour.

```
200 + 80a + 70b + 58 − 12a − 2b
258 + 68(a+b) = 394.
```

Thus 394 bounds each transposition label. Longer orbits use only high cells and score at most 250 per label across the five edges.

# 20   Where the bound is attained

We separately enumerate the rules of Sections 18–19. Twelve symbols comprise both orientations of three lights and six heavy classes. The relaxation admits extra configurations. These are all score multisets reaching 394, with counts of words distinguishing positions and directions.

```
100   100    80    80    34        10
100   100    80    70    44        10
100   100    70    70    54         5
```

Each pattern has one receiving position. Replacing an eighteen by a fifteen raises the light score by ten while increasing the deduction on a marked receiver by ten. The figure gives a cyclic order for the middle line with weights on solid edges and the score on the dashed receiver.

These are equality examples for local rules. Their realization in a host and their simultaneous occurrence on many pentagons remain unsettled.

# 21   The first global inequality

Choose one group of labels for each pentagon H and read all five scores via matching. Write f,b,l for counts of fixed labels, labels in transpositions and labels in longer orbits. Q(H) counts open colours alone.

```
f + b + l = 55      b even      l = 0 or l ≥ 3
Q(H) ≤ 394b + 250l ≤ 21,238 + 38f.
```

When f vanishes, l is odd and at least three, with the largest cost at three. When f is positive use 394(55−f), which agrees with the stated bound at one.

Each Petersen copy has twelve pentagons and fifteen support edges. Each host edge lies on 56² pentagons. Let h be the pentagon count. Rebasing just identifies the same orbits again, and marks are charged at their respective cells. Thus the cell and pentagon sums coincide.

```
h = 92,625 × 56² / 5 = 58,094,400       Σ f = 12P
2,400(I − 15P) ≤ Σ Q(H) ≤ 21,238h + 456P
2,400 I ≤ 1,233,808,867,200 + 36,456 P.
```

# 22   Counting the saving from misses

Call H extremal if f is zero and l is three. Its permutation has one three-cycle and 26 transpositions. Let M count extremal pentagons with at least one successful base, once per starting pentagon. We allow arbitrary other pentagons.

On an extremal miss Section 12 bounds each triple label by 2×40+3×34. The fact that the missed table at weight 30 uses only degree-three cells is what permits 40 here.

```
52 × 394 + 3 × 182 = 21,034.
```

If f is zero away from extremality then l is at least five, giving at most 20,950. For positive f use 394(55−f) from Section 21. Writing δ for the indicator of membership in M yields

```
Q(H) ≤ 21,034 + 242 f + 204 δ
2,400 I ≤ 1,221,957,609,600 + 38,904 P + 204 M.
```

For instance, if P vanishes and I is at least 512,000,000, then M is at least 33,541,130. Distinct successful starts can lead to the same component.

# 23   Components with one triple per used pentagon

We now impose an additional hypothesis. Fix an open component K for which the colour degree on every pentagon is zero or three. This holds for example when all pentagons are extremal and K carries a triple but no transposition anywhere. A miss at one pentagon does not imply this hypothesis.

At one support edge let A be the number of active cells and m,n the numbers of active rows and columns, transposing so m≤n. Each active line has an even number of cells, at least four, by the cubic simple graph of Section 4.

```
2w = 3A      4 ≤ m ≤ n      4n ≤ A.
```

No transposition can be reached. The weight is a multiple of three. In view of Section 8 it remains to exclude A equal to 24, 26 and 28 to obtain 30 or at least 45.

A line of size four is tight. It sends a directed triangle to each of four different partners. Every triple occurs once since each of the four symbols occurs three times and is omitted once. Its partner must use the same triangle in reverse.

# 24   Excluding 24 and 26 cells

Here n is six. With at most five columns each row has at most four cells, giving at most twenty. If m is five or six, take a tight row. It misses two columns. To share at least three columns with another tight row, their missing sets must intersect.

For m equal to five every column has four cells, so only one row misses each column. There are no tight partners and only two loose rows. For m equal to six each hole yields at most one tight partner, with at most one loose row. Neither case gives four partners.

For m equal to four all columns use the same four rows. Their four triples must use each pair in both directions. In order 012,013,023,123 and relative to the increasing cycles the signs must be

```
(+,−,+,−)    or    (−,+,−,+).
```

The first triangle determines the other three by shared edges. Linked columns require opposite sign patterns, so both classes need at least four members. There are only six.

# 25   The six-by-six case at 28 cells

Now n is six or seven. For six, m must also be six or each column has at most four cells. Both sides have four tight lines and two full lines. Each tight row misses two tight columns and each tight column misses two rows.

A tight row needs at least two tight partners, possible only through its two holes. They are distinct, so the missing positions form an eight-cycle. Intersections with its two tight partners each comprise both full columns and one tight column. Both remaining triples for the two full rows contain the two tight columns used in this row.

Fix a full row. Each of the four triangles from tight rows contains a pair of tight columns. The four pairs are distinct and form a quadrangle on these symbols. Each reverse arc must come from the other full row.

The link between full rows weighs 18−12, hence is a permutation on six symbols. The required arcs already have two incidences at each tight column, so the permutation preserves those four symbols. The remaining two must be fixed or swapped, both forbidden.

# 26   Seven tight lines and triple parity

If n is seven, all seven columns are tight. Record each as a four-set of row names. Every triple occurs evenly by pairing across columns. Cancel equal sets in pairs, leaving an odd number of distinct sets. A nonempty remainder has at least five since the four triples of any set need four distinct partners.

If seven remain, at least six symbols occur. Some symbol occurs four times since frequencies are even, at least four and sum to 28. Removing this symbol from its four sets leaves four distinct triples with even pair counts. They are all triples on a common four-set. Indeed each edge of the first triple needs a partner and parity forces the three additional symbols to agree.

Replace the four original sets by that common four-set. Triple parity is unchanged. The three untouched sets were distinct, so cancelling duplicates leaves two or four, impossible.

If five remain they are all four-subsets of a five-set. Fix a set. Each partner replaces one of its symbols. All partners must meet each other in three symbols, so the inserted symbol is the same.

# 27   Repeated columns and component size

In the five-set remainder the cancelled pair cannot introduce a new symbol of frequency two. Hence one four-set occurs three times and four others once each. Every repeated column needs four partners, at most two of them repeats. This requires at least six links across the two classes.

Each single column meets all three repeats in the same triple, usable only once. This permits at most four cross links. Thus 28 cells are excluded.

Let K have E support edges, N states and Hₖ used pentagons. At least four active rows and columns imply minimum support degree at least five. There is no weight 12 or 15. Study 874, Section 21 gives E at least 114. By its Sections 3–4 and Study 872 we have 15Hₖ equal to 6N and N divisible by ten.

A support edge pays 3/(2w) per used pentagon through it, totalling one. Scaling by sixty gives three at weight thirty and at most two elsewhere. At most two thirties occur per pentagon. Rounding Hₖ up to a multiple of four gives

```
60E ≤ 12Hₖ       Hₖ ≥ 572       N ≥ 1,430.
```

# 28   Independent checks

The program examples.py reconstructs the 32-vertex partial graph from parity. It checks girth restrictions, successive common-neighbour matches and agreement of star laps with T. It finds twenty triples, none leading to a transposition in this table. This illustrates the single-base exception without constructing a Moore graph.

For all sixty odd tuples it reconstructs mandatory rows after rebasing. Each fixed i forces six swap edges. Each disjoint index pair among them gives a quadrangle. The degree profiles of Section 6 give 6 and 54 labelled row graphs respectively, all reaching a low cell within two horizontal moves.

Of 90 hole patterns in Section 25, 72 have enough partners. None permits the last permutation. For seven columns we fix the first, sort the supports and check triple parity and pairing directly.

Separately, check.py tests 248,832 five-edge words and recomputes receiver floors, pentagon scores and global thresholds. Each enumeration has a limited domain and gives no existence result for G.

# 29   Scope of the Lean verification

P876.lean uses Std in Lean 4.19.0. The log reports dependencies of 51 theorems. The audit permits only propositional extensionality, choice and quotient soundness.

Gap checks the near-row neighbour argument, five- and six-row arithmetic and transpose counts. Given matchings, the rule carrying active branches across bases and two-flip witnesses, Adjacent derives four occupied cells and the forced edges, checks the specified tuples and obtains the common-neighbour contradiction.

Score checks restrictions on twelves, one-end capacity, score floors and the five-edge cap. Triple and Seven check selected consequences for shapes, orientations, permutations and size. Ledger and Cross derive both aggregate inequalities and numerical thresholds by summing lists of records.

Constructing these inputs remains a paper argument. In particular the passage from reachability to line data, claw preservation across bases, small-table classifications, mark origins, set cancellation for seven columns and the incidence identities are not derived in Lean from the Moore axioms.

# 30   What is still missing

Without Petersen copies the cap on I falls from 531,708,996 in Study 875 to 514,087,028. With no successful extremal pentagons either, the cap falls from 527,642,388 to 509,149,004. Section 21 also gives a lower bound depending on I. Round up and take the larger of the result and zero.

```
P ≥ (2,400 I − 1,233,808,867,200) / 36,456
```

We have not proved that I is at least 514,087,029. A visit puts two nonfixed orbits in one component and cannot be counted as a Petersen copy. The size bound in Section 27 applies to a restricted class of components.

A next test is to trace the two remaining light edges from the four branches shared by two twelves. Every maximizing score pattern directs two long ends to a common receiver. Incompatibility there would lower the cap on transposition scores further.

## Inputs from the series

Study 872, Sections 2–4 and 10–13. Study 873, Sections 3–9. Study 874, Sections 3–13 and 21. Study 875, Sections 4–9, 15–19 and 23.
