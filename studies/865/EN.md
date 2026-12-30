# Labelled obstructions on residual row graphs

*Forcing Petersen subgraphs from paired occurrences*

Zijia Zhang  ·  2026-12-31  ·  Working paper, not peer reviewed

Research, writing and formalization assisted by ChatGPT.

Assume a simple strongly regular graph with parameters (3250,57,0,1). For a fixed flag delete paired anchor edges to form a residual graph on 56 rows. Containment in a 56-cycle forces at least 28 distinct Petersen copies, even when the whole cycle remains.

```
R ⊆ C₅₆ + e,     e joins positions of equal parity     ⇒     P ≥ 28.
```

There is also a test using only counts by source. At least 26 pairs at each of 55 sources give P≥1. Meeting this threshold at all 56 sources gives P≥28.

## Scope

These tests avoid the excess W. At 1,484 records a single-flag model has at most one completion without transpositions. Equal counts can give different outcomes. We have no proof that any flag in the host must trigger a test.

# 1  Why retain the source row

Let P count Petersen subgraphs by vertex set. Study 864, Section 8 associates a derangement σ to each flag. Each transposition gives a copy. Each recorded pair forbids both directions for σ.

In the absence of transpositions, forgetting orientation gives a 2-factor, a collection of disjoint simple cycles covering every vertex. The ordinary 2-factor test admits a full 56-cycle.

## Proof strategy

A record also names its source r. Section 6 proves that every arrow of σ outside a transposition occurs with the same orientation in exactly one auxiliary permutation. That permutation must continue along a long cycle.

When all residual edges lie on a common ring, deleting the source itself breaks the ring. No long cycle fits in the remaining path. The parity argument of Section 8 allows additional chords.

We prove the host results first, then examine the limits of the information retained at one flag.

# 2  Root, rows and two columns

Adjacent vertices have no common neighbour. Distinct nonadjacent vertices have one, denoted by μ. Fix an edge ix and distinct neighbours u,v of x other than i. Write F=(i,x,u,v) for this ordered flag. With root i use

```
T = N(i) ∖ {x},       card(T) = 56,
Uᵣ = μ(u,r),       Vᵣ = μ(v,r),       r ∈ T.
```

The children of row r are its neighbours other than i. Two rows cannot share a child, as this gives a square through i. A child has a unique neighbour among the children of each other row, by taking its common neighbour with that row vertex.

The vertex Vᵣ cannot meet u, since x already meets u and v. The vertex μ(u,Vᵣ) must be some Uₛ. Exchanging u and v gives the inverse matching, so the rule below defines a permutation. Independence within a row excludes fixed points.

```
σ(r)=s     ⇔     Vᵣ ∼ Uₛ.
```

# 3  Ten vertices for a transposition

Suppose σ(r)=s and σ(s)=r. Join i to x,r,s. Their child pairs are (u,v), (Uᵣ,Vᵣ) and (Uₛ,Vₛ). The children form the hexagon

```
u  —  Uᵣ  —  Vₛ  —  v  —  Vᵣ  —  Uₛ  —  u.
```

Opposite vertices have the same parent. This is the rooted Petersen graph. Unique rows and distinct columns within a row give ten distinct vertices. Every nonedge already has a common neighbour inside this graph, so an extra edge would give a triangle.

Write c(F) for the number of transpositions. Removing x from the neighbours of i in the copy recovers the pair {r,s}. Copies at this flag are distinct. Dashed lines show the two required cross edges.

```
P ≥ c(F),       0 ≤ c(F) ≤ 28.
```

# 4  What a record contains

Abbreviate the ordered child pair (u,v) in row x by F. Its crossed neighbour in row r is Fᵣ=(Vᵣ,Uᵣ). For source r define πᵣ on 54 anchors. In the rule below d is a child of row t.

```
Dᵣ = T ∖ {r,σ(r)}.
πᵣ(z)=t    ⇔    U_z ∼ d ∼ Vᵣ,     d ∈ N(t) ∖ {i}.
```

The chart G(i,z) of Study 864, Sections 3 and 6 tests two crossed adjacencies at anchor z. Put Jᵣ(t)=μ(Vᵣ,t). On the eligible anchors the test is exactly

```
U_z ∼ Jᵣ(t),     U_t ∼ Jᵣ(z)     ⇔     πᵣ(z)=t,   πᵣ(t)=z.
```

Thus FFᵣ occurs at both z and t. Write the record as (r,{z,t}). Repeatedly deleting vertices of current degree below nine gives each chart's 9-core. One may retain records whose edge survives at both anchors, or at least one.

Any subset of valid records is allowed. Count a pair once.

# 5  Domains of the auxiliary permutations

If z differs from r and σ(r), then U_z and Vᵣ are distinct and nonadjacent. Their common neighbour d is neither i nor a neighbour of i, since the latter would put the two cells in one row. In row x it would have to be v and meet U_z, which is impossible. Thus it has a unique row t in T.

Row independence excludes t=z,r. If t=σ(r), the only neighbour of Vᵣ in row t is U_t, which cannot meet U_z.

## Recovering the input

For t in Dᵣ take the unique neighbour d of Vᵣ in row t. It lies outside column u since t differs from σ(r). The vertex μ(u,d) gives the unique U_z, recovering z. If z=r then d meets two distinct children of the same row, giving a square. If z=σ(r) there is a triangle.

This proves that πᵣ is a derangement of 54 points. A long cycle will mean one of length at least three.

# 6  Exact partition of directed row pairs

Theorem 1. For z distinct from t the multiplicity of z→t across all auxiliary permutations is

```
0    if σ(t)=z,             1    if σ(t)≠z.                      (1)
```

Take the unique neighbour d of U_z in row t. If σ(t)=z then d=V_t, and no member of column V can be adjacent to d.

Otherwise d lies outside column V. Its common neighbour with v is the unique possible Vᵣ. This gives existence and uniqueness of r. The row restrictions of Section 5 put both endpoints in Dᵣ.

## The orientation matters

The missing arrows are those of the inverse of σ. If t=σ(z) and σ(t)≠z, then z→t occurs once and t→z never occurs. The forward arrow therefore lies on a long cycle of some πᵣ.

```
σ²(z)≠z    ⇔    z→σ(z) lies on a long cycle of some πᵣ.        (2)
```

The permutation arguments below also apply to abstract derangements on the stated domains satisfying (1). Claims about the host and its copies require the host hypotheses.

# 7  Edges available to each source

By (1) at most one source records an unordered pair. Let h count selected records and hᵣ those from source r. Delete these h unordered pairs from K₅₆ to obtain the residual graph R. Every arrow of σ remains in R.

```
Sᵣ = { z ∈ T ∖ {r}  ∣  z is untouched by records of r }.
Lᵣ = R[Sᵣ],                 card(Sᵣ) = 55 − 2hᵣ.
```

The candidate set Sᵣ still contains the unknown σ(r). Every long cycle of πᵣ lies in Lᵣ. A record of another source on the same pair would reuse a direction. An endpoint already paired by this source cannot take part in a long cycle.

## A residual edge with no common source

If zt belongs to R but to no Lᵣ, neither direction can occur in an auxiliary permutation. Even an unrecorded transposition would need both endpoints free. By (1), σ must exchange z and t.

# 8  A parity test for one chord

Fix r and label the rows with two values in any way. Among the 54 arrows of πᵣ the number of crossings in one direction equals the number in the other. Thus the number of arrows with both ends on the same side is even.

Remove all transpositions of πᵣ, including any that have gone unrecorded. Each removal costs either zero or two same-side arrows. The number left on long cycles is still even.

```
card{ z ∈ Dᵣ ∣ πᵣ²(z)≠z ∧ bit(z)=bit(πᵣ(z)) } ≡ 0  (mod 2).
```

An unordered pair contributes at most one direction to the long cycles of one permutation. If Lᵣ has a single same-side edge, remove it from long-cycle consideration. It might still be an unrecorded transposition.

Parity applies to all long cycles of one source together. Two disjoint odd cycles can each contribute one same-side edge. Applying the deletion independently to every component needs additional justification.

# 9  Turning local deletions into bounds

In each Lᵣ repeatedly delete vertices of degree at most one and their incident edges. Every long cycle survives each step intact. The test in Section 8 can be interleaved, using all remaining candidate edges of the source at each step.

Let B be the union of the surviving edges over all sources. Let D count rows of degree below two in B. When σ²(z)≠z, the incoming and outgoing arrows of σ at z use distinct pairs. Both remain in B by (2). Hence

```
2c(F) ≥ D.                                                     (3)
```

If B has no 2-factor then c(F)≥1. We use nonexistence of a 2-factor here only as a sufficient test. B can lose the very edges supporting transpositions. The doubled-edge accounting of Study 864 cannot simply be applied to B.

## Verifiable deletion orders

Give the remaining vertices of each source bounded integer ranks. If among any two distinct neighbours at least one has larger rank, a maximum-rank vertex on a long cycle gives a contradiction. We now supply explicit ranks.

# 10  Forcing 28 copies despite a 2-factor

Theorem 2. Fix a cyclic order of the 56 rows. Suppose for every r all edges of Lᵣ join consecutive positions, except possibly one additional edge joining positions of equal parity. Each πᵣ then consists entirely of transpositions, and

```
c(F) = 28,                   P ≥ 28.
```

Use position parity to exclude the additional edge by Section 8. Deleting r breaks the ring into a path. With clockwise distance from r as rank, the two neighbours on the path differ in rank by two. Section 9 excludes long cycles. Apply (2) and Section 3.

It suffices that R itself lie in the ring plus one same-parity chord. Different sources may also have different exceptional chords. The figure shows the ring, a removable chord and the path after deleting a source.

# 11  A threshold by source counts

Call a source dense if hᵣ≥26. Its records occupy at least 52 eligible anchors. At most two are left, too few for a long cycle. Thus πᵣ has 27 transpositions on Dᵣ. With 26 recorded pairs, the last pair follows in the full charts.

Survival of the inferred pair in the 9-cores does not follow. Write K for the number of sources with exactly 26 recorded pairs. Counting these completions gives

```
c(F) ≥ h + K − 1484.                                          (4)
```

Indeed σ occupies 56−c(F) distinct unordered pairs, disjoint from every record. This leaves at most 1540−56+c(F) pairs.

## Theorem 3

If the 55 sources other than r are dense, σ exchanges r with σ(r). Otherwise (2) requires a long cycle through r. The only source still capable of a long cycle is r itself, whose domain excludes r.

Thus 1,430 suitably distributed records can force P≥1. With all 56 sources dense, 1,456 suffice for P≥28.

# 12  The critical size of 1,484

Let H count all pairs before selection. Let m count unordered pairs used in both directions on long cycles. The directions then have different sources. By (1), exactly 56−2c(F) pairs are used in just one direction. Counting gives

```
3024 = 56 × 54 = 2H + 56 − 2c(F) + 2m.
H + m = 1484 + c(F).                                          (5)
```

Suppose h=1484 and c(F)=0. Since H≥h, we have H=h and m=0. The 56 edges of R are exhausted by the directed cycles of σ. Every long-cycle arrow follows σ, so the source stays constant around each cycle.

Source r is outside every cycle it supports. An unpaired eligible anchor in its own component would force πᵣ through the entire component, a contradiction. In the component of r, the only point other than r untouched by its records is therefore σ(r).

```
Sᵣ ∩ component(r) = {σ(r)}.                                (6)
```

# 13  An exact test at the critical size

The single-flag model retains the 56 rows, a derangement σ, derangements πᵣ on Dᵣ and (1). Records must be transpositions of the indicated πᵣ. With 1,484 distinct recorded pairs, Section 12 gives a test without an orientation search.

First check that each source gives a matching avoiding itself and that R is 2-regular.

Next recover σ(r) by (6). Check that the singleton is adjacent to r, that the outputs form a permutation and that it has no transpositions.

Remove σ(r) from each Sᵣ. Require the remainder to be a union of whole components of R. Require every vertex to occur in exactly one remainder.

## Sufficiency and uniqueness

At each source swap the recorded pairs and follow σ on the remaining components. This defines πᵣ exactly on Dᵣ. Edges outside R supply both directions. Each edge inside supplies only the σ direction. This verifies (1), with every choice determined.

Failure excludes zero transpositions. If R is 2-regular, σ must then pair off some even cycle, since a long orbit on a cycle must go all the way round. Half the shortest even length is thus a lower bound. Success certifies compatibility only within this model.

# 14  Equal counts, different outcomes

We construct two single-flag models with identical selected totals, identical degrees of the recorded graph and exactly the same distribution of counts by source.

```
h = 1484,      deg(recorded) = 53 at every anchor.
54 × 27 + 2 × 13 = 1484.
```

Both residual graphs are already 2-factors. On the left a single 56-cycle forces 28 transpositions by Section 10. On the right two 28-cycles allow σ to have no transpositions.

The right-hand example also shows that the threshold of 55 dense sources in Section 11 cannot be lowered to 54 within this model. Realization by actual 9-cores remains open for both examples.

# 15  Two paths for the zero-swap model

Use vertices 0 through 55, with 55 distinguished. Label each finite pair by its sum modulo 55 and the pair of the distinguished vertex with y by 2y modulo 55. Each label j gives a perfect matching Mⱼ. For finite x its finite partner would be j−x. If that is x, use the distinguished vertex instead.

Read two lines at a time to get paths A and B. Close each in the displayed order to make a 28-cycle. Let σ advance around these two cycles.

```
A    44 45 21 1 25 18 34 22 10 13 17 20 15 47
     35 28 40 33 38 16 42 27 30 54 37 8 39 11
B    23 52 31 2 29 12 49 0 19 55 36 6 4 5
     41 7 14 26 53 46 24 43 51 9 50 3 48 32
```

The 54 path edges use labels 1 through 54 once each. Both closing edges have label zero, and every edge of M₀ stays in its own half. The Lean kernel checks these finite assertions.

# 16  Assigning sources to the two cycles

For each nonclosing path edge r→σ(r) let πᵣ swap the 27 remaining pairs of its matching. These 54 sources use M₁ through M₅₄ once each.

At the last point 11 of A use M₀ inside A minus its closing edge and follow σ inside B. Interchange the halves for the last point 32 of B. Each has 13 transpositions and one 28-cycle.

## Checking every edge

Every edge off the two cycles survives in a unique matching, supplying both directions once. Each cycle edge is deleted from its matching and supplied in the forward direction alone by the last point of the opposite half. Every source omits precisely itself and its successor.

```
c(F)=0,       H=h=1484,       m=0.
```

From just the unordered pairs with their sources, the procedure of Section 13 reconstructs σ and all 56 permutations πᵣ. This tests simultaneous feasibility of the stated necessary conditions.

# 17  Translates for the single ring

Work modulo 56 with σ(r)=r+28. These 27 pairs cover every vertex except 0 and 28 exactly once. Their directed differences, second minus first modulo 56, run from 27 down to 1.

```
(21,48) (45,15) (18,43) (38,6) (29,52) (11,33)
(39,4) (49,13) (44,7) (16,34) (30,47) (8,24)
(17,32) (36,50) (46,3) (10,22) (20,31) (55,9)
(26,35) (53,5) (51,2) (19,25) (37,42) (23,27)
(54,1) (12,14) (40,41)
```

Translate every pair by r to give the 27 transpositions of πᵣ. For any nonantipodal edge exactly one orientation has difference between 1 and 27. This determines a unique starting pair and translate. All antipodal pairs are omitted, verifying (1).

```
c(F)=28,       H=1512,       m=0.
```

The equality of counts with the preceding example concerns selected records. There are 28 further full records in this example.

# 18  Leaving one ring

Join the following order cyclically. Retain the records of Section 17 whose unordered pairs do not lie on this ring.

```
 0 28 18 46 42 14 12 40 41 13 49 21 48 20
31  3  4 32 17 45 15 43 27 55  9 37  6 34
 8 36 51 23  2 30 47 19 25 53 35  7 26 54
 1 29 52 24 16 44 38 10 22 50 39 11 33  5
```

Every other edge is antipodal. Of the 28 remaining edges, exactly 14 come from translate 0 and 14 from translate 19. These sources retain 13 pairs each. Each of the other 54 sources has 27.

## Dropping another record

There are 2×378=756 chords joining positions of equal parity. Omitting the record for any one reduces h to 1483. Section 10 still forces all transpositions. The independent program runs the parity and degree deletions for all 756 omissions.

# 19  Allocation with a fixed first child

Return to the host. Fix i,x,u and let v range over the other 55 children. For distinct z,t let d be the neighbour of U_z in row t and b that of U_t in row z.

Vertices b,d cannot be adjacent. Otherwise the unique neighbour of d in row z would be both b and U_z, impossible since U_z misses U_t. Let p=μ(b,d). It is neither i nor x, and cannot meet i since b,d have different rows.

If p meets x take v=p. It differs from u by triangle exclusion at u,U_z,d. Then b=V_z and d=V_t, so σ exchanges z and t.

Otherwise take v=μ(x,p). If v=u, then p=U_z by uniqueness at u,d, impossible since p meets b in row z. Thus p=Vᵣ and πᵣ exchanges z,t. Conversely uniqueness recovers p and v.

```
Σᵥ (H(i,x,u,v) + c(i,x,u,v)) = 1540.                         (7)
```

The cases are disjoint. The dashed edges are fixed before v is assigned.

# 20  Across flags and over the whole graph

Restrict Section 19 to pairs through a fixed anchor. The total is now 55. A flag with 1,484 records and no transposition uses 53 pairs there. The other 54 flags together have only two left at that anchor, including any transpositions.

When Section 10 applies, H=1512 and c=28. That flag takes all 1,540 pairs. Each of the other 54 flags has zero full records and zero transpositions.

## Counting by unordered claws

A claw A consists of centre x and an unordered triple of neighbours {i,u,v}. In any Petersen copy containing A, deleting the root and its neighbours leaves the hexagon of Section 3. Children with one parent are opposite by girth. Thus each of the six readings has the same c(F), the number c(A) of copies containing A.

Every copy gives ten claws, once at each centre. Consequently

```
Σ_A c(A) = 10P,               Σ_F c(F) = 60P.                  (8)
```

# 21  A global certificate without W

For each reading of A choose any subset of valid records. Take the largest certified local bound below, then the maximum over the six readings. Call the result b(A), using zero when there is no positive certificate.

```
⌈D/2⌉,     h+K−1484,     1 if Section 11 or 13 forces a swap,
1 if B has no 2-factor,     28 for Section 10 or 56 dense sources.
```

The deficiency bound of Study 864 on the original R may also be used. If M distinct claws trigger Section 10, then (8) gives

```
10P ≥ Σ_A b(A) ≥ 28M.
M ≥ 1    ⇒    P ≥ max(28, ⌈28M/10⌉).                        (9)
```

The separate 28 comes from distinct copies at one flag. Formula (9) needs no control on the excess W of Study 864. Finding even one positive obstruction suffices for positivity.

If P=0, all 1,540 pairs at each fixed i,x,u must be full records, and each flag has at least two sources with at most 25 full pairs. We have no contradiction from these conditions.

# 22  Formalization and independent checks

P865.lean proves the main result from adjacency axioms and a complete, duplicate-free enumeration of 56 rows. Seen requires sound symmetric records. Under the chord conditions Flag.main produces 28 distinct ten-vertex sets, each with the fifteen Petersen edges.

Lean also proves both thresholds of Section 11, direction recovery under tightness and unique allocation in Section 19. Tightness assumes no transpositions and coverage of every residual edge by σ. The kernel checks finite input data of both constructions.

The chart interpretation, sufficiency of the reconstruction, aggregation across flags and claw multiplicities are proved in prose. Global arithmetic uses stated counting inputs. The accompanying README.md lists the boundaries.

Independent code checks both 56-row models, 1,680 compatible families over all 265 six-row derangements, and all 60 and 10,500 flags of the Petersen and Hoffman–Singleton graphs. Both small hosts have no full records. Models exercise the paired branch.

# 23  Remaining question and references

At one flag, 1,484 records are the most that zero transpositions can accommodate. Sections 15 and 16 attain this limit even with the entire directed partition. Attainment in an actual host remains unsettled.

One next test is to combine (7) with the reversed flag. For the same row pair z,t, exchanging u and v inverts σ. No such correspondence for all paired records is assumed. With P=0 one must realize all allocations, orientation constraints and unique common neighbours simultaneously.

We have not proved that every hypothetical degree-57 Moore graph contains a Petersen graph or settled the existence of the host.

## Earlier work in this repository

Study 864, Survival of paired edges in 9-cores, Sections 3–9. Chart definitions, paired occurrences and the ordinary 2-factor test.

```
studies/864/ZH.md      studies/864/EN.md
Git   115b1573044f77682f0069ac012ed29b8c71d62e
```
