# Four-cycle propagation and sparse tests across claws

*Local tests for Petersen copies and the limits of one table*

Zijia Zhang  ·  2026-12-31  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a simple strongly regular graph with parameters (3250,57,0,1). Count Petersen copies P by vertex set. Three branches of a claw give a permutation on 56 labels. Four-cycles in this paper are permutation orbits.

Study 866 used five specified positions of pairing degree at least 53 each. Either of the following new conditions suffices for P≥1.

One H position has degree at least 53 and admits the prescribed six steps. Alternatively, two neighbouring claws give the same label and both prescribed two-step paths exist at the central claw.

## Where propagation stops

Four complete paths on a four-cycle send its sources to a cycle of length 2, 4 or 8. A return from a target of length 4 is blocked. Yet a full abstract table allows 14 four-cycles to feed one another with no transposition. Existence of a trigger in the host remains open.

# 1  Starting at a claw

Choose distinct neighbours i,u,v of a centre x. Adjacent vertices have no common neighbour. Distinct nonadjacent vertices have a unique common neighbour μ. This excludes triangles and quadrangles. Start with labels at i.

```
T = N(i) ∖ {x},        card(T) = 56.
C_z = z,        B_z = μ(u,z),        A_z = μ(v,z).
```

The branches are the neighbourhoods of i,u,v with x removed. They are disjoint and pairwise perfectly matched. For example, z cannot meet v since then i,v would share both x and z. The same argument works in reverse.

```
A_z ∼ C_z,      B_z ∼ C_z,      A_z ∼ B_s(z),      j = s⁻¹.
```

The last matching defines the permutation s. A fixed point would make a triangle on the three vertices of a row. Write sz, s²z and jz for function application. Orbit length always means least positive period.

# 2  From a transposition to ten vertices

If sk=t and st=k, root at i and take neighbours x,k,t with respective children (u,v), (B_k,A_k), (B_t,A_t). The children form this hexagon.

```
u — B_k — A_t — v — A_k — B_t — u.
```

The ten vertices are distinct. Opposite children have a common parent. These fifteen edges give a Petersen graph. Every missing edge already has a common neighbour inside the graph, so no extra edge can occur.

Conversely, the two other neighbours of i in a copy through this claw recover its transposition. Thus the number c of transpositions counts these copies exactly.

# 3  Triples and three pairings

Write E(a,b,c) when a vertex d meets A_a, B_b and C_c. Any two coordinates give at most one triple. The allowed projections are exactly

```
∃c E(a,b,c)   ⇔   a≠b,   sa≠b.
∃b E(a,b,c)   ⇔   a≠c,   sa≠c.
∃a E(a,b,c)   ⇔   b≠c,   sc≠b.                         (1)
```

For a=b the common neighbour is C_a, which has no neighbour on the C branch. For sa=b the two points are adjacent. Otherwise take the common neighbour d and recover c from μ(i,d). The other projections follow by the branch matchings. There are 3024 entries.

Count an unordered pair only when both entries occur. All three maps are involutions. The anchors on the right determine the pair within its reading.

```
H   (a,b,c) ↦ (a,c,b)                  {b,c}
V   (a,b,c) ↦ (c,b,a)                  {a,c}
L   (a,b,c) ↦ (jb,sa,c)                {sa,b}
```

# 4  Three arrows without reverses

Fix z and put t=sz and p=jz. Section 2 applies immediately if s²z=z. Otherwise (1) supplies three unique labels.

```
E(h_z,z,t),           E(z,b_z,p),           E(p,t,l_z).    (2)
```

In the H reading the first entry is an arrow z→t with source h_z. Its reverse t→z is missing everywhere since sz=t. The V reverse of the second would be E(p,b_z,z), excluded by sp=z. The L reverse of the third would be E(z,z,l_z), also excluded.

These entries supply starting points. Each step below tests that a partner in a different reading is present. Row size 54 alone does not guarantee any step.

## Coordinate convention

The V source b_z is indexed by its first coordinate z. This lets the two neighbouring claws take the same input even though their missing arrows use different endpoints.

# 5  Reading the source at a neighbour

Let k=h_z and take the first witness d. It is distinct from and nonadjacent to x. Set D=μ(x,d). It differs from i,u,v because d meets a child on each branch and cannot also meet its parent.

Move to centre v, root x, with first and second branch parents A_z and A_k. Labels now belong to N(x) with v removed. The H pair with source D and anchors i,u consists of

```
E′(D,i,u),       E′(D,u,i).
μ(D,A_k)=d,     μ(i,A_z)=C_z,     μ(u,A_z)=B_t.
```

B_z witnesses the first triple and C_t the second. Conversely the witnesses are fixed by μ(u,C_z) and μ(i,B_t). Hence d meets B_z, C_t and A_k, recovering the original E(k,z,t).

For fixed z, a transposition at z excludes this neighbouring pair. Otherwise k,d,D are all unique.

# 6  Joining the two neighbouring claws

Likewise E(z,b_z,p) gives a pair with anchors v,i at centre u, root x, with branch parents B_z and B_b, where b=b_z. The projections and witnesses are

```
μ(i,B_z)=C_z,     μ(v,B_z)=A_p,      A_z, C_p.
```

The sources D and F of the neighbouring pairs may differ. Compare the row labels of their second branches A_k and B_b in the central claw. They agree exactly when both meet the same C vertex.

```
k=b     ⇔     μ(i,A_k)=μ(i,B_b).
```

One can read the two neighbours before testing four pairs at the central claw. Label comparison does not inspect whether B_k meets A_sk. That is the reverse edge sought when A_k already meets B_sk.

A histogram of pair counts per claw loses this information. The comparison identifies the same vertices in three different claws.

# 7  Four records locate a transposition

Theorem 1. Let k=h_z and b=b_z. If both paths below have their two steps, then b=s²k. Agreement of the two neighbouring labels forces a transposition at k.

```
(k,z,t)   →L   (p,sk,t)   →H   (p,t,sk)
(z,b,p)   →L   (jb,t,p)   →V   (p,t,jb)
```

The last triples agree in their first two coordinates, so sk=jb. Apply s to get the claim. If k=b, Section 2 constructs the copy.

Reversing the second path gives the walk L,H,V,L starting at the first entry. It uses four specified central records. Counting the two neighbouring records as well gives at most six, with prescribed intersections.

# 8  Six steps and one high degree

Append H,V. With k=h_z the full six steps are

```
(k,z,t)   →L   (p,sk,t)   →H   (p,t,sk)
             →V   (sk,t,p)   →L   (z,s²k,p)
             →H   (z,p,s²k)   →V   (s²k,p,z).
```

The last entry identifies h_p=s²h_z. Let d_H(z) count H pairs incident to anchor z.

## Theorem 2

If the six steps exist and d_H(z)≥53, k itself is in a transposition.

The initial entry gives s²z≠z. The three distinct labels z,t,p cannot partner z in H, so the 53 others are all paired. By (1) there is E(k,y,z). If y≠p the pairing with z gives E(k,z,y), forcing y=t. But E(k,t,z) is forbidden.

Thus y=p. Comparison with the last entry gives k=s²k. At most 59 specifically placed pairs suffice. An arbitrary set of size 59 carries no such guarantee.

# 9  Comparing the three tests

Study 866 used the following five positions. A position consists of a reading and a label. Its degree counts distinct partners of that label.

```
H(z),    V(z),    H(sz),    V(sz),    L(jz).
```

Each degree was at least 53, a total of at least 265 endpoint incidences. A pair may contribute twice. Thus 265 does not count distinct pairs. Both new tests change the hypotheses and avoid simultaneous density at the five positions.

```
I      k=b,       LH from (k,z,t),       LV from (z,b,p).
II     d_H(z)≥53,      LHVLHV from (k,z,t).
```

Test I can work at very low degree. Test II needs no separate comparison of neighbouring labels. Neither assumes period four at z. These are sufficient conditions in terms of records. If the entire s is available, testing s² directly is quicker.

We now study what six-step paths constrain even when neither test fires directly.

# 10  Propagating around a four-cycle

Theorem 3. Let C be a four-cycle starting at z. Suppose all four positions admit the six steps from their H sources. Put k=h_z. Each move to the predecessor advances the source by two.

```
h_z=k,     h_jz=s²k,     h_j²z=s⁴k,     h_j³z=s⁶k.
h_j⁴z=s⁸k=h_z.
```

The orbit D of k has length 2, 4 or 8. By (1), k differs from z, sz and jz. If k=s²z then h_jz=z, requiring the forbidden E(z,jz,z). Thus D and C are disjoint. Write C→D for this relation.

Length 2 yields a copy. At length 4 the sources agree at opposite positions. At length 8 all four sources differ. Dark points mark the distinct source values.

# 11  A repeated branch forces period eight

For a∈C take d_a witnessing E(h_a,a,sa) and let D_a=μ(x,d_a). The symbol D_a denotes a host vertex whereas D is an orbit of labels.

## Shared vertices

If D_a=D_b and h_a=h_b, the two witnesses are common neighbours of D_a and A_h for the shared source h. These two vertices are distinct, hence d_a=d_b. The witness has a unique row on the C branch. Thus sa=sb and a=b.

```
D_z = D_s²z     ⇒     h_z ≠ h_s²z     ⇒     s⁴k ≠ k.
```

Under Theorem 3, reusing one fourth branch at opposite positions forces D to have length eight. No prior assumption of P=0 is needed.

Replace v by an external F. Its matching to B contains the reverse sa→a exactly when F=D_a, since then μ(F,C_sa)=μ(C_sa,B_a). This recognizes repetition using neighbouring matchings.

# 12  Forced entries between two four-cycles

Assume C→D with D also of length four. Fix a∈C and put K=h_a. Since s⁴K=K the sources at both neighbours equal s²K. Write the path of Section 8 at a, ja and sa to obtain the following entries.

```
            c = a                           b = a
      (s²K, ja, a)                     (K, a, sa)
      (jK, s²a, a)                     (jK, a, s²a)
      (sa, K, a)                        (sa, a, K)
      (s²a, jK, a)                     (s²a, a, jK)
```

The left column comes from step 6 at a, steps 3 and 4 at sa, and step 1 at ja. The right comes from the start at a, step 3 at ja, step 5 at sa, and step 2 at ja. These cost no additional pairs.

In each column the uniqueness of two-coordinate projections eliminates four possible phases in D.

# 13  Blocking a return at both ends

Theorem 4. If C→D and both have length four, then for any a∈C and d∈D both entries below are impossible.

```
E(d,jd,a),               E(jd,a,sd).                      (3)
```

For the first entry use the left column. For d equal to s²K or jK, coordinates one and three force jd into C. For d equal to sK or K, coordinates two and three force d into C. Both contradict disjointness.

For the second entry use the right column. If d is sK or K, coordinates one and two force sd into C. If d is jK or s²K, coordinates two and three force jd into C. This exhausts D.

If h_d=c lies in C, the first L step requires E(jd,sc,sd). Step 5 would require E(d,jd,s²c). Both are excluded by (3). Even the first returning pair is unavailable.

# 14  A test with one or two four-cycles

Corollary. Suppose the permutation at a claw satisfies the following conditions.

There are exactly one or two four-cycles. There is no eight-cycle. Every position on every four-cycle admits the six steps. Then P≥1. No other orbit lengths need be restricted in advance.

Start at C. With no transposition, Theorem 3 requires a different four-cycle D. Starting at D then requires a third one, since neither a loop nor a return to C is possible. This contradicts the count.

More generally, if there are no transpositions or eight-cycles, at least one four-cycle and all the required paths, repeated transfer eventually forms a directed circuit on at least three four-cycles.

# 15  Charging H pairs without overlap

Even if only one start z on C completes its six steps, it uses two H pairs. In terms of source and unordered anchors, with k=h_z, they are

```
step 2      jz      {sz,sk}
step 5       z      {jz,s²k}.
```

Proposition. The H pairs used at these two stages by all successful starts on four-cycles are mutually distinct.

Within one stage the anchors determine the source, recovering the start. If step 2 at z equals step 5 at y, equality of sources gives y=jz. The latter anchor jy=j²z=s²z must be sz or sk. The first gives a fixed point, the second gives k=sz, contrary to (1).

A four-cycle with complete paths therefore uses eight distinct H pairs. This count uses only H, with no charge to V or L.

# 16  A bound with three vertices fixed

Fix i,x,u and let v vary over the other 55 branches. Study 865, equation (7), assigns each unordered row pair once, to an H pair or to a transposition.

```
Σ_v (H_v + c_v) = 1540 = 56×55/2.
```

To see the allocation, take the neighbour of B_z in row t and that of B_t in row z. They cannot meet, since the first would have both B_z and the second vertex as neighbours in row z. Take their common neighbour w.

If w meets x, take v=w for a transposition. Otherwise take v=μ(x,w). Then w is an A point giving an H pair. Uniqueness recovers the two cases in reverse.

Let R count successful starts on four-cycles across the 55 tables, Q the four-cycles with all paths complete and B the transpositions. Section 15 gives

```
8Q+B ≤ 2R+B ≤ 1540,      R ≤ 770,      Q ≤ 192.          (4)
```

# 17  The parity refinement

For each C→D draw just the eight H anchor edges from Section 15. Every label in C occurs twice. By h_ja=s²h_a the other eight ends are sk and s²k as k runs over the four sources with multiplicity.

```
card(D)              2          4          8
degree on D          4          2          1
```

Superpose these edges on the 56 labels for fixed i,x,u. Unique allocation gives a simple graph. Let Q₈ count transfers to eight-cycles. Only those targets can contribute odd degree. At most 8Q₈ vertices have odd degree.

Even degrees are at most 54 and odd degrees at most 55. Summing gives

```
16Q ≤ 56×54 + 8Q₈,              2Q ≤ 378 + Q₈.             (5)
```

Thus Q≤189 if no target has length eight. Reaching 192 requires at least six transfers to eight-cycles. These bounds apply to all 55 tables together.

# 18  Two tables that pass the tests

The following 56-label tables satisfy (1) and projection uniqueness in full. They do not specify adjacency on 3250 vertices. All counts are recomputed from entries by check.py.

## One position reaches 53

The first table sat has k=b=4, p=3 and t=1 at z=0, with 4 and 5 exchanged. Both new tests pass. The path visits

```
(4,0,1), (3,5,1), (3,1,5), (5,1,3),
(0,4,3), (0,3,4), (4,3,0).
```

The three counts are 1041, 992 and 1220. The largest over starts of the minimum of the five degrees in Section 9 is only 42. The total 3253 is also below 4425.

## Just four at the start

Table ring1 has lengths 4, 2 and 50. The same path survives at d_H(0)=4. The total is 35+52+38=125. All four starts on the unique four-cycle identify the same transposition.

# 19  Why 52 cannot replace 53

Proposition. Assume only (1), unique projections and a fixed-point-free permutation. Four H degrees of 52 on the same four-cycle together with four complete six-step paths do not force a transposition.

Use full52. The permutation cycles each consecutive block of four labels. At starts z=0,1,2,3 the sources are 4,6,4,6. At each start exactly one partner y=8+z is missing beyond the three forbidden positions.

```
E(k,y,z),        E(s²k,z,y),        k=h_z≠s²k.
```

Both directions exist with different sources. Thus y≠p no longer forces the reverse at the same source in Section 8. The three totals are 1079, 1013 and 1308.

Witness.certificate uses six bits per entry with 63 for a hole. The Lean kernel checks holes, inverse lookups, permutation, four paths and degrees. This proves sharpness at the table level only. Attainment in a host is unknown.

# 20  Three models without swaps

Table 4_6 starts on (0,1,2,3) and targets (4,5,6,7,8,9,10,11). All four paths exist, with h₀=4 and b₀=6 but no transposition. The eight-cycle alternative in Theorem 3 is needed at the projection level.

The second table ring3 has three four-cycles and a 44-cycle. Write Cᵣ for the four-cycle with consecutive labels starting at 4r.

```
C₀ → C₁ → C₂ → C₀.
```

The third table ring14 consists of 14 four-cycles. All 56 starts complete the six steps. The rule is Cᵣ→Cᵣ₊₁ with indices modulo 14. There are neither eight-cycles nor transpositions.

```
                    H         V         L       H charged
4_6             1034     1001     1225           8
ring3              50         52         59         24
ring14           169       163       165       112
```

This obstructs relaxing two to three in Section 14. Realizability at a host claw remains unknown.

# 21  Independent checks of the constructions

Rows a and columns b store c. Dots mark holes. Other symbols are indexed from zero in the string abc. For each table the checker tests the permutation, 3024 entries and exact equality of the three projection sets. Each set also has size 3024, proving uniqueness.

The three ring tables are supplied in full. The search fixed the paths and used exact cover with one use per allowed projection, branching on a projection with the fewest options. Verification reads only the results.

The other three use the extension of Study 866. Keep a table on 16 labels and five tables on eight labels. The latter are indexed as follows, one group for each b.

```
D(p,b,x)=16+4(5p+b)+x,    p∈{0,1},    b mod 5,    x mod 4.
```

For distinct groups a,b in one layer use group 3(a+b) modulo 5 with coordinate −x−y modulo 4. Add every ordering of the following triples for d=0,1,2,3.

```
(4d+x, D(0,a,y), D(1,a+d+1,−x−y)).
```

# 22  Global counting and the missing step

Fix an ordering at each unordered claw or inspect all six orders, counting each claw at most once. Let M count claws passing Theorem 1, Theorem 2 or Section 14. A Petersen copy has ten centres, each specifying one of its claws.

```
10P = Σ_A c(A) ≥ M,            P ≥ ⌈M/10⌉.
```

Pairs selected by a 9-core filter also suffice if each retained record is an actual pair. A missing record does not imply absence in the full table. Survival of some endpoints alone does not certify a complete path.

For P=0 equation (7) of Study 865 gives a mean H count of 28. This does not force label agreement or the concentration needed in Theorem 2. Equations (4) and (5) restrict propagation from above and give no lower bound on M.

The next question is whether circuits of length at least three persist when neighbouring sources, fourth branches and anchor allocations must be realized jointly on one base edge.

# 23  Verification and references

P867.lean assumes symmetric loopless triangle-free adjacency, at most one common neighbour for distinct vertices and existence for distinct nonadjacent vertices. Flag.triple constructs the projections. Flag.crossClaw, onePosition and twoOrbits yield ten distinct vertices and fifteen edges under the stated conditions. Degrees also use a complete duplicate-free roster of 56 rows.

Lean also checks the neighbouring pairs, repeated branch, period restrictions, both return obstructions and distinct H charges. Allocation and degree sums in Sections 16–17 are manuscript arguments. Lean checks the arithmetic from the stated counting inequalities. Global multiplicity and the other five models are checked outside Lean.

## Earlier work in the repository

Study 865, Section 19 gives fixed-branch allocation. Study 866, Sections 1–10 give the five-position test and three readings. The verification guide maps statements to declarations.

```
studies/865/EN.md       studies/866/EN.md
Git  4b43b9605eb9750a60aeecaa9e526eaaf706775f
```
