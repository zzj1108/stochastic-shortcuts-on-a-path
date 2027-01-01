# Long claw orbits and reversed matchings

*Study 883   ·   Two directions and an obstruction at period six*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

In a hypothetical Moore graph of degree 57 and diameter two, let P count Petersen copies, N count open hexagon states and V count claw positions of period at least five. Let L count pentagon positions of period at least three.

Reading the same grid edge in two directions splits L among the claw periods. Let X₄ count four consecutive reversed steps on five distinct labels, and let Lᵥ be the share of L assigned to V. We prove

```
7N/3 − 3L ≤ X₄ ≤ V ≤ X₄ + 3Lᵥ
```

When P = 0 and each pentagon has one three-cycle and 26 transpositions, the lower bound on V rises from 2,865,990,400 to 3,598,625,334. If all of V then comes from period six, at least 338,884,000 pairs of fully reversed six-cycles are necessary.

We do not establish unconditional positivity of P.

# 02   States and global counts

The host is simple with 3,250 vertices and no triangles or quadrangles. Distinct nonadjacent vertices have a unique common neighbour μ. Write T and H for the numbers of unoriented hexagons and pentagons.

```
T = 2,662,660,000           H = 58,094,400
```

Add the common neighbour of each opposite pair of a hexagon to obtain a nine-point state. The hexagon is the core and the added vertices are tips. A flip replaces a tip by the common neighbour of the other two tips.

Count Petersen copies by vertex set. The ten deletions of each copy form one closed component. We count over all remaining components, called the open part. Every position is counted together with its state.

```
N = T − 10P
```

For these facts and the window descriptions see Study 872, Sections 2–4 and 8–10. Study 873, Sections 3–5, gives the two readings of a grid edge.

# 03   A fourth branch at a claw

Fix a centre x and three neighbours called branches. The other 56 neighbours of each branch are its children. Host edges perfectly match the children of any two branches. A k-cycle of the lap permutation yields a cyclic list of 3k children vᵢ with parents Rᵢ indexed modulo three.

Open orbits have k ≥ 3. The claw and vᵢ through vᵢ₊₄ form a state Qᵢ. Sliding one step is a flip. Choose one orientation per orbit. The cyclic core order is

```
x    Rᵢ    vᵢ₊₃    vᵢ₊₂    vᵢ₊₁    Rᵢ₊₁
```

Let dᵢ meet vᵢ and vᵢ₊₄, and let Dᵢ be its parent at x. The endpoints are in different branches and are not matched to each other. Their matches vᵢ₋₁ and vᵢ₊₅ in the third branch differ. Thus Dᵢ is outside the claw.

```
dᵢ = μ(vᵢ,vᵢ₊₄)          Dᵢ = μ(x,dᵢ)
```

# 04   The other period at a grid edge

At base edge xA with A = Rᵢ, take the other neighbours of x as rows and those of A as columns. Their common neighbours are cells. Select rows B = Rᵢ₊₁ and C = Rᵢ₊₂ and columns vᵢ and vᵢ₊₃.

```
          vᵢ         vᵢ₊₃
B         vᵢ₊₁       vᵢ₊₄
C         vᵢ₋₁       vᵢ₊₂
```

The top left and bottom right cells are adjacent. The row matching gives period k at x. The matching from left column to right gives the row permutation σ at A, with σ(B) = C. The edge entering the top right cell comes from dᵢ. The one leaving the bottom left goes to dᵢ₋₁.

```
σ⁻¹(B) = Dᵢ             σ(C) = Dᵢ₋₁
```

Thus period three at A is equivalent to Dᵢ₋₁ = Dᵢ. This grid edge occurs in both Qᵢ₋₁ and Qᵢ. If m counts these equalities along the track, they give 2m incidences with a neighbour of period three.

# 05   When a pentagon leaves a transposition

Use the pentagon Hᵢ through x, Rᵢ, vᵢ, vᵢ₊₁, Rᵢ₊₁ in that order. Each vertex has 55 external labels, matched in star order. A fixed point gives a closed component. At x take the third branch C = Rᵢ₊₂ as label and write p for a lap.

Starting at C in star order one visits vᵢ₋₁, vᵢ₋₂, vᵢ₋₃ and dᵢ₋₃ before arriving at Dᵢ₋₃. Going backwards visits vᵢ₊₂, vᵢ₊₃, vᵢ₊₄ and dᵢ before Dᵢ.

```
p(C) = Dᵢ₋₃           p⁻¹(C) = Dᵢ
```

The position at Hᵢ has period at least three exactly when Dᵢ differs from Dᵢ₋₃. Write ℓ for the number of changes. The two tests have different offsets.

```
m = Σ [Dᵢ = Dᵢ₋₁]          ℓ = Σ [Dᵢ ≠ Dᵢ₋₃]
```

# 06   Splitting the pentagon count

Each core edge indexes the pentagon on the three-edge arc centred at it and the tip joining the ends. L counts edge positions of pentagon period at least three. In Qᵢ the edge xRᵢ₊₁ uses Hᵢ and xRᵢ uses Hᵢ₊₃. Both use the third-branch label at x from Section 5.

The track therefore contributes 2ℓ ends of long positions. Sum ℓ over k equal to three, equal to four and at least five to define L₃, L₄ and Lᵥ. Every long position has two ends, giving an exact partition.

```
L = L₃ + L₄ + Lᵥ
```

Let M, W and V count the corresponding claw positions. Each claw orbit contributes 3k positions, one per window, with six positions per state.

```
M + W + V = 6N
```

# 07   Rigidity at spacing four

When Dᵢ = Dᵢ₊₄, the two meeting points share both this parent and vᵢ₊₄. Girth forces them to coincide. This point meets all three children below.

```
vᵢ       vᵢ₊₄       vᵢ₊₈
```

For k = 4 the next child vᵢ₊₁₂ equals vᵢ. Unique meetings force Dᵢ₊₈ to be the same. The three colours are constant or pairwise distinct.

For k ≥ 5 three equal colours would let a single point meet vᵢ and vᵢ₊₁₂. These are distinct siblings and already share their own parent, a contradiction.

# 08   Four columns at period four

Set k = 4. Arrange the twelve D values in columns by residue modulo four, with stride four down each column. Call a constant column flat and a column of three distinct values split.

```
D₀    D₁    D₂    D₃
D₄    D₅    D₆    D₇
D₈    D₉    D₁₀   D₁₁
```

Compare neighbouring columns. At the wrap from last to first rotate the first up one place. Rowwise agreements contribute to m. Rotate the right column down one more place and count mismatches for ℓ, since the difference of indices changes from 1 to −3.

With both columns split an agreement becomes a mismatch on the second comparison. With one split column there is at most one agreement and at least two mismatches. Two flat columns agree everywhere or nowhere in both comparisons.

# 09   Cost of an ordinary four-cycle

Call a period-four orbit special if all twelve D values coincide and ordinary otherwise. Section 8 bounds each pair's contribution to m − 2ℓ.

```
flat / flat      +3       flat / split     −3
split / flat     −3       split / split     0
```

If there is a split column, flat pairs do not outnumber mixed pairs. With one split column both counts are two. With at least two split columns there is at most one flat pair and a nonconstant binary pattern gives at least two mixed pairs.

If all columns are flat but their colours differ, the ring has at least two colour changes. Thus m is at most six and ℓ at least six. In both cases

```
m ≤ 2ℓ
```

An independent enumeration labels colours in order of first occurrence. There are 594,267 nonconstant partitions under Section 7. At ℓ = 4 a word can have m = 8. This equality concerns the word constraints alone.

# 10   The special orbit on 21 vertices

Suppose the fourth branch is always D. Name the original branches A, B and C. Number four children at A along the track and use matches from A to number the other three groups. The original track includes the segment below, modulo four.

```
Aⱼ   Bⱼ   Cⱼ₊₁   Aⱼ₊₁   Bⱼ₊₁   Cⱼ₊₂
```

By Section 7 the stride-four triple starting at Aⱼ consists of Aⱼ, Bⱼ₊₁ and Cⱼ₊₃. Its common neighbour is Dⱼ. Thus A preserves indices and B to C, C to D, D to B each add one.

This is the 21-point chart of Study 873, Section 13. Conversely, cyclically permuting B, C, D gives special orbits on ABC, ACD and ADB. Any branch may serve as A.

For instance Bⱼ matches Aⱼ, Cⱼ₊₁ and Dⱼ₋₁. In the new indices A to D, D to C, C to A all add one.

# 11   Only one special branch per nine-window track

Every core neighbour of a special centre has period three because all twelve comparisons Dᵢ₋₁ = Dᵢ hold. Conversely, at such a neighbour A consider the columns of Section 4. The row permutation cycles on B, C, D. All three row transitions have special orbits at x.

On the nine-window track at A a branch carrying one special contact carries all three. If two branches did so, take a window with both in the core. The other neighbours of the two special centres have period three. Together with A they form an alternating triple of threes, excluded by triangle-freeness in Study 881, Section 7.

Let S count special centre positions. Each gives two incidences and a nine-window track receives at most six. Let 2b count all 3,4 core edges. With Section 9 this gives

```
2S ≤ 6(M/9)       3S ≤ M       b ≤ S + 2L₄
```

The symbol S is local to this study.

# 12   Accounting for the three budgets

Count edges with their states. A₃₃ counts adjacent threes, 2B adjacent fours and Aᵥᵥ edges with both periods at least five. Use A₃ᵥ and A₄ᵥ for mixed edges. Study 881, Section 9, and Study 882, Sections 5–7, give

```
A₃₃ ≤ L₃            B ≤ L₄
```

Every edge of the first kind is long. The second kind pairs up by the opposite edge, with at least one long edge per pair. Both ends of each long edge in these tests are charged to the same period class.

Count incidences at the three classes and eliminate the two mixed terms.

```
2M = 2A₃₃ + 2b + A₃ᵥ
2W = 4B + 2b + A₄ᵥ       2V = 2Aᵥᵥ + A₃ᵥ + A₄ᵥ
6N + Aᵥᵥ = A₃₃ + 2B + 2b + 2V
```

Replacing every part by L before addition would reuse the same long positions and weaken the next estimate.

# 13   A stronger lower bound for V

Counting runs of threes gives M ≤ 2N + A₃₃. Three separate runs on six sites could only be singletons in the forbidden alternating triple. By Section 11,

```
2b ≤ 2M/3 + 4L₄ ≤ 4N/3 + 2A₃₃/3 + 4L₄
```

Insert this into the identity of Section 12. The result takes two useful forms.

```
14N + 3Aᵥᵥ ≤ 6V + 5L₃ + 18L₄
V ≥ 7N/3 + Aᵥᵥ/2 − 5L₃/6 − 3L₄
```

Dropping Aᵥᵥ and pooling losses gives V ≥ 7N/3 − 3L. Crucially the coefficient of Lᵥ in the precise estimate is zero, leaving it available to control changes of reverse match.

For N = T and L = 871,416,000, rounding gives V ≥ 3,598,625,334, an increase of 732,634,934 positions over Study 882, Section 22.

# 14   A measurement on two matchings

Fix x and an unordered pair of branches A, B, using a fixed order for the pair. Identify their labels by direct matching. Each other branch C gives a permutation gᶜ from A through C to B. For any distinct labels a and b precisely one C sends a to b.

The child of A labelled a and the child of B labelled b are nonadjacent. Their unique meeting specifies C. Equal labels would give a triangle. Hence every directed arc has a unique reverse match through some D.

In Section 3 take A and B to be Rᵢ and Rᵢ₊₁. On the labels of vᵢ and vᵢ₊₃, the backward arc uses C and its reverse uses Dᵢ. Along this side of the orbit, the reversing branches thus give the D word sampled every third step, up to reversal.

# 15   Upper bounds from reversed runs

For r ≥ 4 let Xᵣ count directed records. Choose x, a branch pair, distinct C and D and a starting label. Take r successive steps of gᶜ. Require every step to be reversed by gᴰ and at least five distinct labels to be visited. Wrapping is allowed.

Two tables suffice for this test. Swapping C and D and walking back from the endpoint pairs the records, giving Xᵣ/2 unoriented pairs. The five-label condition selects exactly k ≥ 5 for r ≥ 4. Each such orbit offers k starts on each of three sides.

Read the reversing branches cyclically on one side. One change spoils at most r − 1 starts. A constant word keeps all starts. Otherwise a run of n equal entries keeps max(0,n + 1 − r) starts.

```
Xᵣ ≤ V ≤ Xᵣ + (r − 1)Lᵥ
```

# 16   Separating periods of six and above

Let R count positions of period at least six. Let Y count five reversed steps on six distinct labels, directed. Let Z count directed starts on fully reversed five-cycles. Visiting exactly five labels in five steps forces a return to the start.

```
X₅ = Y + Z          Y ≤ R ≤ Y + 4Lᵥ
V ≤ Y + Z + 4Lᵥ
```

In the bound for R one may use four times the changes on periods at least six alone. A second test avoids reading every start. Call a side fully reversed if its reversing branch is constant, and cut otherwise.

A nonconstant cyclic word changes at least twice. For an integer t ≥ 1 count k on a fully reversed side and only max(0,k − 2t) on a cut side. Sum over sides with k ≥ 5 to form Eₜ.

```
V ≤ Eₜ + tLᵥ
```

# 17   A ten-point obstruction at period six

Take k = 6 with indices modulo eighteen. If D₀, D₄, D₉ and D₁₃ all equal S, Section 7 gives d₀ = d₄ and d₉ = d₁₃. We obtain the hexagon

```
v₀   d₀   v₈   v₉   d₉   v₁₇   v₀
```

The two d vertices differ since otherwise one would meet adjacent v₀ and v₁₇. The opposite pairs have parents R₀, S and R₂. Adding these and x gives ten distinct vertices and fifteen edges forming Petersen.

The inner hexagon shows the children. Dashed segments join children to parents. The test rotates to every index.

# 18   At most eight stride-four agreements

Still at period six, let hᵢ indicate Dᵢ = Dᵢ₊₄. Section 7 gives hᵢ + hᵢ₊₄ ≤ 1. Stepping by four splits the eighteen positions into two nine-cycles, each admitting at most four selections.

```
0   4   8   12   16   2   6   10   14
1   5   9   13   17   3   7   11   15
```

If Dᵢ = Dᵢ₊₁ but hᵢ is zero, then Dᵢ₊₁ differs from Dᵢ₊₄. This is a change at stride three, with distinct indices charging distinct changes. Consequently

```
m ≤ Σ hᵢ + ℓ ≤ 8 + ℓ
```

When ℓ ≥ 4 we already have m ≤ 3ℓ. With fewer changes the ten-point obstruction becomes relevant.

# 19   Three cyclic words of length six

Assume P = 0. Separate the eighteen entries by index modulo three into three cyclic words of length six. Each changes zero times or at least twice. Thus when ℓ ≤ 3 at least two words are constant.

Two constant words cannot have the same colour. Choose i with i and i+4 in those two words. Adding nine stays in the same words, so equal colours would produce the Petersen copy of Section 17.

With three constant words the colours are pairwise distinct and m vanishes. With exactly two, each entry of the third word has differently coloured neighbours and can agree with at most one. Thus m ≤ 6 while ℓ ≥ 2. Together with Section 18,

```
m ≤ 3ℓ           (k = 6, P = 0)
```

If L₆ counts changes at period six, the number of 3,6 edge occurrences is at most 6L₆.

# 20   Limits on the contribution of period six

Let P = 0 and let V₆ count positions of period six. Other positions in V offer at most two incidences with threes each. The first incidence identity of Section 12 and b ≤ M/3 + 2L₄ give

```
A₃ᵥ ≤ 6L₆ + 2(V − V₆)
2M + 3V₆ ≤ 3V + 3L₃ + 6L₄ + 9L₆
```

If all V positions have period six, then 2M ≤ 3L₃ + 6L₄ + 9L₆. Substitution in the last equation of Section 12 yields

```
6N ≤ 2V₆ + 2L₃ + 8L₄ + 3L₆ ≤ 2V₆ + 8L
```

Let Z₆ count directed starts on fully reversed six-cycles. A cut side of length six changes at least twice, giving V₆ ≤ Z₆ + 3L₆. Substitute before pooling the losses.

```
6N ≤ 2Z₆ + 9L
```

# 21   Global tests and the extremal branch

Substitute Section 15 into Section 13, using r ≥ 4 and the three disjoint change counts.

```
7N ≤ 3Xᵣ + 3(r − 1)L
70P ≥ 18,638,620,000 − 3Xᵣ − 3(r − 1)L
```

When P = 0 the 55 pentagon labels have no fixed point. At least three lie outside transpositions. At the minimum on each pentagon there is one three-cycle and there are 26 transpositions. Each three-cycle gives fifteen long positions.

```
L = 15H = 871,416,000
```

The resulting floors for Xᵣ follow. Fully reversed short periods can wrap, so these rows cannot be added.

```
r        Xᵣ                 Xᵣ / 2
4     3,598,625,334      1,799,312,667
5     2,727,209,334      1,363,604,667
6     1,855,793,334        927,896,667
7       984,377,334        492,188,667
8       112,961,334         56,480,667
```

# 22   Exclusions and the remaining gap

Still assume P = 0 and L = 15H. If periods in V are at most eight, at least 112,961,334 directed starts must lie on fully reversed cycles of lengths five through eight. Eight reversed steps then cover a whole cycle.

If V consists only of period six, write n for the number of claw six-cycles and z for the number of unordered pairs of fully reversed six-cycle sides. Each pair has two directions and six starts per direction. Rounding Section 20 gives

```
V₆ = 18n ≥ 4,502,316,006     n ≥ 250,128,667
Z₆ = 12z ≥ 4,066,608,000     z ≥ 338,884,000
```

Heavy concentration of reverse matches remains possible in the estimates. Even the totals M = W = 0, V = L = 6N and X₄ = X₈ = 0 pass the tests of Section 21. No realization in a host is asserted.

# 23   Independent checks

After auditing the axiom reports, check.py generates constrained period-four partitions in first-occurrence order. Of 262,144 binary words at period six, 4,386 pass the stride-four and nine-apart exclusions. This enumeration tests only two colours. Sections 18 and 19 handle arbitrary colours.

The file examples.py constructs the special 21-vertex chart and checks 96 ordered readings. It then builds a partial period-six graph and verifies degrees and common-neighbour counts on the indicated ten vertices.

Finally 18 permutation systems are tested. We compute X₄ through X₈ both by reversing-branch words and by direct permutation pairs. Starting with cyclic translations, trades exchange a whole alternating cycle between two tables, preserving disjointness. These tests check the counting method without imposing all cross-centre conditions.

# 24   Formal scope and reproduction

P883.lean uses Lean 4.19.0 and Std. Matches checks reverse changes under normalized matching. Chart proves meeting identities and the ten-point pattern under specified incidences. Four checks the column inequality. Six treats the nine-cycle count, changes and period-six deductions.

Runs proves the bounds on reversed windows from run records. Ledger derives global inequalities, copy tests and numerical consequences from counting records. Axiom dependencies are printed for every theorem.

Building the records from the graph, reindexing windows, propagation of special orbits, interpreting the period-six strands and inputs from earlier studies remain paper arguments. Lean does not derive these records directly from Moore graph axioms.

After extraction use the environment in README.md. The second command also checks all page pixel digests in both languages.

```
sh replay.sh
PAGES=1 sh replay.sh
```
