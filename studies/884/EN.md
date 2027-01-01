# Counting fully reversed six-cycles

*Study 884   ·   Shifts on shared branches and four-step overlaps*

Zijia Zhang  ·  2027-01-01  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

In a hypothetical Moore graph of degree 57 and diameter two, fix a pair of branches at a centre. Two other branches may induce mutually reversed six-cycles. We count such pairs with their branch pair and cycle support.

Assuming no Petersen copy, the number z of unordered pairs of fully reversed six-cycle sides satisfies

```
z ≤ 1,141,130,250
```

Even if just four reversed steps are required, at most 13,693,563,000 directed starts have period six on both sides. The reason is that unpaired sides themselves face restrictions on where they can occur.

We also give absolute bounds for X₄ and X₈ over all periods. A gap remains between our upper estimates and the necessary bounds in Study 883.

# 02   Host graph and two counting levels

The simple host has 3,250 vertices, no triangles or quadrangles, and a unique common neighbour for distinct nonadjacent vertices. P counts Petersen copies by vertex set, H and T unoriented pentagons and hexagons.

```
H = 58,094,400             T = 2,662,660,000
```

Each hexagon is the core of a nine-point state obtained by adding the common neighbours of its three opposite pairs. These are the tips. A flip replaces one tip by the common neighbour of the other two. The ten deletions of a Petersen copy form a closed component. The remaining N states are open.

```
N = T − 10P
```

We pass between positions in open states and readings at three branches of a fixed vertex. We use the correspondences of Study 872, Sections 2–4 and 8–10, and Study 883, Sections 3–6.

# 03   Each claw orbit has three sides

Fix a centre x. Its neighbours are branches. Each branch has 56 other neighbours called children. Host adjacency perfectly matches the children of different branches. Write f(A,B) for the matching from A to B. Reversal gives its inverse.

A k-cycle of the lap through A, B, C strings together 3k children. Count the orbit once regardless of start or direction. Call it a face. Its three sides are indexed by AB, BC, CA.

For an unordered branch pair AB choose an order. Identify labels by the direct match. Travel from A through a third branch C to B, then directly back to A to obtain gᶜ.

```
gᶜ = f(B,A) ∘ f(C,B) ∘ f(A,C)
```

Each arc between distinct labels occurs in exactly one gᶜ by the unique meeting of the two children. Fixed points would give triangles. A two-cycle gives a Petersen copy as in Study 868, Section 2.

# 04   What counts as a pair

On AB pair a six-cycle of gᶜ with a six-cycle of gᴰ if they are inverse on the same six labels. C and D must differ. Uniqueness of the owner of a reverse arc gives at most one mate per side.

A full pair contributes two directions, with six starts each. Let z count unordered full pairs globally. One claw six-cycle may be paired separately on its three sides.

Use Xᵣ from Study 883, Section 15. Fix a centre, a branch pair, distinct C and D, and a starting label. Follow gᶜ for r steps with every arc reversed by gᴰ, visiting at least five distinct labels. Wrapping is allowed. Xᵣ counts these directed records.

Let Qᵣ be the part where both relevant cycles have period six. Six steps cover a full six-cycle, hence

```
Q₈ = 12z             Q₈ ≤ Q₄             X₈ ≤ X₄
```

# 05   A loss at changes of pentagon type

For each core edge in an open state take the three-edge arc centred on it and the tip joining its ends. Match outside labels around the resulting pentagon in star order. Call the position short in a transposition and long otherwise.

On one side of an open orbit record the reversing branch at each step. Equality of consecutive reversing branches is exactly one short test. By Study 883, Sections 4–6 and 14, the short flags on the two edges incident to a core centre are two consecutive tests of that circular word.

Explicitly, along a track of children vᵢ let Dᵢ be the parent of the common neighbour of vᵢ and vᵢ₊₄. At the window starting with vᵢ the tests are

```
[Dᵢ₋₃ = Dᵢ]             [Dᵢ = Dᵢ₊₃]
```

Advancing the window by three positions moves this pair one place along its side. Reading backwards leaves the total unchanged.

# 06   Absolute bounds for X₄ and X₈

Let Y count open states with both long and short core edges. Four reversed steps require three successive short tests. Write e and f for the first two binary tests and q for the indicator of a start counted in X₄.

```
2q + [e ≠ f] ≤ e + f
```

Each mixed state has at least two changes around its core. Each short edge contributes two on the right. Write B for the total number of pentagon labels in transpositions. Each accounts for five short positions. Summation gives

```
X₈ + Y ≤ X₄ + Y ≤ 5B
```

There are 55 labels per pentagon. Transpositions use at most 54, or at most 52 without a fixed point. Fixed points total 12P since a copy has twelve pentagons.

```
X₄ + Y ≤ 15,685,488,000
X₄ + Y ≤ 15,104,544,000 + 120P
```

# 07   Necessary conditions for equality

If X₄ reaches the first bound, Y vanishes and each pentagon has 27 transpositions and one fixed point, so P = 4,841,200. If P = 0 and X₄ reaches the second bound, every pentagon has one three-cycle and 26 transpositions.

The latter case also requires Y = 0. A flip preserves the pentagons avoiding the removed tip and slides their four-label windows by one. Neighbouring states thus share a test of the same type. Every open component must be entirely short or entirely long.

In the example below dashed edges are long. Two changes cost at least one start.

# 08   Orienting a six-cycle

Fix a centre x and take both orientations of each period-six face. One orientation induces a directed six-cycle at each branch. Record the six children and their cyclic order, ignoring the starting point.

A corner record consists of a branch with this supported directed order. Choose an origin once per distinct record, numbering the children from 0 through 5. Matching along a directed side carries the source order to the target order, hence acts by translation in these coordinates.

```
j → j + s          (mod 6)
```

Traversing three sides advances exactly one step in the starting order. The three shifts sum to one modulo six. Reversing a face also reverses the orders in its corner records. The new traversal still advances by one.

```
s₁ + s₂ + s₃ ≡ 1    (mod 6)
```

# 09   Cancelling shifts across paired sides

Let F count the period-six faces at x. In a full pair let the first face traverse B to A and the second A to B. The arriving order at A is given by gᶜ and the departing order by the inverse of the other table. They agree on the support.

The same direct matching transports the common order to B. Thus the origins at B agree as well. The mutually inverse transfers have shifts summing to zero modulo six. Reverse both faces to cancel a second time.

Write zₓ for unordered pairs and u for unpaired sides, both before orientation. Include both orientations of each unpaired side in the sum.

```
3F = 2zₓ + u         Σ s ≡ 2F    (mod 6)
```

Hence u = 0 implies that three divides F. For any period k ≥ 3 the same proof shows that complete pairing at that period requires k to divide twice its face count.

# 10   Unpaired sides must continue

Take corner records as vertices. Each oriented face contributes a triangle of directed edges and gives one arrival and one departure at each of its corners. Removing opposite paired edges preserves the balance.

If B to A and A to B meet at the same corner record, they must pair. Their orders agree, so reading both tables in the fixed convention gives inverse cycles. Reversing a single face changes the directed order of a six-cycle, ruling out self-cancellation.

Project to the branches, drawing just one edge for each pair with a surviving side. On arrival at a branch one must leave along a different branch pair. Removing isolates gives a simple graph of minimum degree at least two.

A nonempty support has at least three edges. With three, the degree sum is six and the support must be a triangle. Its edges denote branch pairs, not host adjacency.

# 11   Counting with arbitrary Petersen count

For now allow arbitrary P. Each three-branch permutation on 56 labels has at most nine six-cycles. At nine, the two remaining points form a transposition. Thus the smaller capacity of eight needs an additional hypothesis.

At a fixed centre and unordered branch pair AB let p count period-six sides, with zₐ full pairs and uₐ sides left over. There are 55 possible third branches.

```
2zₐ + uₐ = p ≤ 55 × 9 = 495
zₐ ≤ 247
```

There are 3,250 × 1,596 such choices globally. Count each full pair only at the branch pair where it occurs. It follows that

```
z ≤ 1,281,189,000          Q₈ ≤ 15,374,268,000
```

Neither face needs a mate on its other sides. The same numerical bound for Q₄ requires control of partial matches.

# 12   At most one extra start per unpaired side

Suppose one unpaired six-cycle side offers two distinct Q₄ starts. Two four-step intervals on six arcs must intersect. Uniqueness on a shared arc makes the reversing branch the same for both intervals.

Their union contains five consecutive arcs. After five steps the reverse permutation, also of period six, must close on the sixth. This contradicts the absence of a full mate. The second period condition is essential here.

Read a partial record backwards from its endpoint. This gives a record on another unpaired side, since every reverse arc on a fully paired side is already determined. Thus the extra count eₐ is even and at most uₐ.

```
Q₄(AB) = 12zₐ + eₐ ≤ 12 floor(p/2) ≤ 2,964
Q₈ ≤ Q₄ ≤ 15,374,268,000
```

# 13   Local capacity without a copy

Assume P = 0 throughout Sections 13–18. At a fixed centre there are 29,260 choices of three branches. Nine six-cycles leave a transposition, forcing a Petersen copy. Write d for the total number of six-cycles missing from capacity eight.

```
F = 8 × 29,260 − d = 234,080 − d
```

If d is zero, every triple must attain eight six-cycles. Now F has remainder two modulo three. Section 9 shows that u cannot vanish, since otherwise three would divide F.

There are exactly 440 sides at each branch pair. Pairing removes two at a time and leaves an even number. Section 10 requires at least three branch pairs with a positive remainder. Together these constraints give

```
d = 0    ⇒    u ≥ 6
```

# 14   A bound and three candidates

For d equal to one, F is odd, so u is odd too. Whenever any sides are left, at least three remain. For d at least two it suffices to take u nonnegative.

```
2zₓ = 702,240 − 3d − u
3d + u ≥ 6         zₓ ≤ 351,117
z ≤ 3,250 × 351,117 = 1,141,130,250
```

Only the following parameters can attain the local bound. In the second row each occupied pair has one side left, in the first each has two. Both supports are triangles.

```
d     u        F           zₓ
0     6     234,080      351,117
1     3     234,079      351,117
2     0     234,078      351,117
```

Rows two and three allow no partial four-step pair. In the first row the two sides on a pair might appear to admit such a match. We exclude this using shared children.

# 15   Transport around the triangle

In row one denote the three branches of the support by A, B, E. Take the two remaining orders W₁ and W₂ arriving at A from B. They are distinct by uniqueness of arc ownership. Regard each as a six-cycle permutation fixing everything outside its support.

After arrival at A there must be a departure at the very same record. It can only lead to E. The next stops must be B and then A. Each step uses a direct host matching, transporting the corner order by conjugation.

```
h = f(B,A) ∘ f(E,B) ∘ f(A,E)
h Wᵢ h⁻¹ ∈ {W₁, W₂}
```

Conjugation is injective, so it permutes the two orders. Two laps return each to itself. The successive sides may come from different faces.

# 16   A nonzero shift after two laps

Put g = h². By the preceding section it commutes with each order and its inverse. The map h is precisely a matching lap through three different branches. A fixed point would give a triangle and a transposition a Petersen copy. Hence g has no fixed point among the 56 children of A.

Write the six points of W₁ in order as w₀ through w₅. Commutation makes g preserve the support of W₁. Its action is determined by the image of w₀.

```
g(wᵢ) = wᵢ₊ₛ          1 ≤ s ≤ 5    (mod 6)
```

Only the restriction of g to the first cycle needs this shift description. The second cycle may use children outside the first, a possibility allowed in the next step.

# 17   Four steps force a full match

Suppose the two sides reverse four steps. Rotate the starting point and put p = W₂⁻¹. Then

```
p(wᵢ) = wᵢ₊₁        i = 0, 1, 2, 3
```

Since p commutes with g, agreement at i implies agreement at i+s. Every orbit of a nonzero shift meets the first four positions. Shifts one and five have one orbit, two and four separate parities, and three gives the dashed pairs below.

All six arcs now agree, contradicting the absence of a full mate. Filled points mark the four initially known arc starts.

# 18   One bound for four and eight steps

Let e count partial four-step starts at x with both periods six. Section 12 gives e ≤ u and therefore

```
Q₄(x) = 12zₓ + e = 18F − 6u + e ≤ 18F − 5u
```

All three rows in Section 14 have e = 0, using Section 17 for the first row. In other cases d = 0 requires u ≥ 8 and d = 1 requires u ≥ 5. These cost at least 40 and 43 respectively from the nominal maximum. With d at least two the face deficit alone costs at least 36.

```
Q₄(x) ≤ 18 × 234,080 − 36 = 4,213,404
Q₈ ≤ Q₄ ≤ 13,693,563,000
```

Equality at the numerical cap requires every centre to be in the table and no partial six-on-six records anywhere.

# 19   What other periods can add

Allow arbitrary P again. Let J count claw positions of period five or at least seven. A period-k face gives k starts on each of three sides. One start gives at most one reversed record of a specified length, as the first arc determines its reversing branch.

A four-step record with just one period six can be reversed and both directions charged to the non-six start. With neither period six charge each direction once to its own start. An eight-step record with one period six forces the other period to be six as well.

```
X₄ ≤ Q₄ + 2J          X₈ ≤ 12z + J
```

If P = 0 and X₈ reaches the Section 6 bound of 15,104,544,000, the other periods must supply at least the following number of positions.

```
J ≥ 15,104,544,000 − 13,693,563,000 = 1,410,981,000
```

# 20   How far an odd lap spreads

Let P = 0 and suppose one centre admits only periods three, four and six. With cycle counts a, b, c the sign is minus one to the power b+c.

```
3a + 4b + 6c = 56
c = 8    ⇒    (a,b) = (0,2)     +
c = 7    ⇒    (a,b) = (2,2)     −
```

Number the children on each branch. A lap sign is the product of its three direct matching signs. Among any four branches the four triple signs multiply to plus one because each matching occurs twice.

Given a negative triple, add each of the 54 remaining branches. Each forces at least one distinct further negative triple. Each negative costs at least one six-cycle. Thus d cannot equal one. Any negative gives d ≥ 55. In Sections 14 and 18 the tightest remaining case has d = 55 and u = 3, with e zero.

```
zₓ ≤ 351,036          Q₄(x) ≤ 4,212,432
```

# 21   The interval that remains

Assume P is zero and each pentagon has its 55 labels in a three-cycle and 26 transpositions. The long position count is L = 15H. Further suppose all claw positions of period at least five arise from six-cycles, so J = 0.

Sections 20–22 of Study 883 give the necessary lower inequality in this case. Combining with Section 14 gives

```
6 × 2,662,660,000 ≤ 24z + 9 × 871,416,000
338,884,000 ≤ z ≤ 1,141,130,250
```

If t centres have an odd lap, Section 20 further subtracts 81t from the upper end. Even taking t equal to 3,250 leaves the inequalities compatible. This interval only describes what the necessary estimates allow.

In general the following sufficient test from Study 883 remains beyond the bounds proved here.

```
3X₄ + 9L < 18,638,620,000    ⇒    P ≥ 1
```

# 22   Many simultaneous full pairs

Keep the entire depth-two tree with 57 branches and 56 children per branch. Arrange 54 branches on a six by nine torus. Divide each set of children into eight blocks of six and two of four, numbered cyclically within blocks.

From (i,j) use the shifts at right within corresponding blocks. Negate on reversal and leave all other pairs empty.

```
(1,0)       0
(0,1)       2i
(1,1)       2i + 1
```

The diagonal splits each square into two triangles. Each lap has shift one under consistent orientation, since the wrap correction of twelve vanishes in both block sizes. Adjacent triangles traverse the common side oppositely.

Reading back the graph gives 162 matched branch pairs and 108 complete triples. Every triple attains eight six-cycles. There are 864 six-cycle faces, 1,296 full pairs and no residual sides.

# 23   Checking the construction and its limits

Checking common neighbours of every pair of the 3,250 vertices excludes triangles and quadrangles. Around any Petersen vertex and its three neighbours the other six vertices form a cycle visiting the three branches twice in order. Testing every centre and triple by six steps of the available child matches finds no such cycle. The Petersen graph itself returns one copy as a control.

Only 58 vertices have degree 57. Another 3,024 have degree seven and 168 have degree one. The example lacks complete matchings at neighbouring centres.

We also check Section 9 on a six by six torus with six labels before and after deleting a diagonal matching, and on a triangle with twelve labels and shifts zero, zero, two.

```
F       u       2F mod 6       Σ s mod 6
72      0           0               0
70      4           2               2
 2      6           4               4
```

# 24   Formal scope and reproduction

P884.lean uses the Lean 4.19.0 standard library and prints axiom dependencies for 57 theorems. It checks shift summation, two-lap rotation and propagation from one-lap transport, the cost of adjacent type changes, pair and start bounds, and the sign implication of Section 20.

The formalization takes local maps, lists and count records as input. Deriving these inputs from the host is a paper argument. This includes the pentagon correspondence, support after cancellation and construction of the conjugation action from residual sides. The lower bound from Study 883 is used as a previous result.

Run these commands in the extracted directory. The first rebuilds and compares logs byte for byte. The second also checks each rendered page digest. See README.md for dependencies and theorem entry points.

```
sh replay.sh
PAGES=1 sh replay.sh
```
