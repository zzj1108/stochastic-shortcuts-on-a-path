# A sharp gap in the plane count for the parameters of PG(3,q)

Zijia Zhang · Study 253 · Part II · 2 January 2027 · Working paper

## 1. The gap theorem

Let q ≥ 2 be an integer. Put r = q² + q + 1 and v = q³ + q² + q + 1. Take a set of v points and a family of lines, each of size q + 1, such that each pair of distinct points lies on exactly one line. A set is closed if it contains the join of any two of its distinct points. Count all closed r-sets as planes and let N be their number.

> Theorem. Either N = v or N ≤ v − 2q² = q³ − q² + q + 1.

This implication uses only the design axioms. For every prime power q, Theorem 2.3 and Proposition 2.4 of Jungnickel [1] identify the full case and supply the lower endpoint. Thus the maximum for a design of these parameters not isomorphic to the classical point-line design is exactly v − 2q². This answers the dimension-three case of the question following Proposition 2.4. The binary case was already known [1, Remark 2.7].

### Incidence counts

A closed set of size 1 + qt has t internal lines through each of its points, by partitioning the other points. Thus there are r lines through a point in the full design and q + 1 in a plane through one of its points. From a point outside a plane H, each line meets H at most once. Joining that point to all r points of H exhausts its r lines. Consequently every line not contained in H meets H exactly once.

For distinct planes H and K take a point of K outside H. Its q + 1 internal lines in K meet H in distinct points and account for the whole intersection. The intersection is closed and has q + 1 points, so it is a line.

Write k(g) for the number of planes containing a line g and p(x) for the number through a point x. The planes on g are disjoint off g and each uses q² further points. Hence k(g) ≤ q + 1. Counting pairs of a plane through x and a second point gives

> (r − 1)p(x) = ∑ k(xz) ≤ (v − 1)(q + 1), summed over z ≠ x.

Thus p(x) ≤ r. If every line has k(g) = q + 1, equality holds at each point and Nr = vr by counting incidences. Finally a plane contributes one or q + 1 incidences on g, giving the identity

> ∑ p(x) = N + q k(g), summed over x on g.     (1)

---

## 2. Projection from an exterior point

Fix a plane H and a point x outside it. For z ≠ x project z to the unique point f(z) of xz on H. Thus f fixes H. Each plane A through x has a trace H ∩ A, a line of H. A point z ≠ x belongs to A exactly when f(z) belongs to its trace, by closure along xz. This also proves that different planes through x have different traces.

Let G be the family of traces and let d(y) count its lines through y in H. We have |G| = p(x) and d(y) = k(xy). Call a line of H missing if it is not in G. Every missing line meets every trace exactly once. Indeed the corresponding plane cannot contain that missing line, since its intersection with H would then be the line itself.

### A witness for each missing line

Fix a missing line l. Form S from x and the points projecting onto l. Its q + 1 rays each contribute q points off x, giving |S| = r. If S were closed it would be a plane through x with trace l. Therefore some line j meets S in at least two points and is not contained in S.

The line j avoids x since a ray meeting S off x lies entirely in S. Its projection is injective, for two points with the same image would lie on a single ray. Write T for the image of j. Then |T| = q + 1 and T has at least two points on l and one outside l. Thus T is not a line. No plane through x contains j, as that would put T on its trace. Each such plane meets j once, so the membership equivalence under projection gives

> Every trace meets T in exactly one point.     (2)

### Degrees on a secant

Let b be any line of H with m = |b ∩ T| ≥ 2. Then m ≤ q and b is missing by (2). If y lies in b ∩ T, both b and the join of y to any point of T outside b are missing. If y lies in b outside T, traces through y meet T outside b at distinct points. Consequently

> d(y) ≤ q − 1 on b ∩ T, and d(y) ≤ q + 1 − m on the rest of b.     (3)

Taking b = l shows that every point of the chosen missing line has degree at most q − 1. The witness constructed for l is important here. It guarantees that l itself is a secant, even if some other line contains more points of T.

---

## 3. From a missing line to the global gap

### The local bound

Suppose first that some line b of H contains m ≥ 3 points of T. Since every trace meets b exactly once, summing (3) over b gives

> p(x) ≤ m(q − 1) + (q + 1 − m)² ≤ r − 2q.

The difference between the last two expressions is (m − 3)(q − m) ≥ 0. If every line of H meets T in at most two points, the q joins from each point of T to the other points of T are distinct missing lines. This leaves degree at most one there. Summing over T using (2) gives p(x) ≤ q + 1 ≤ r − 2q, valid also for q = 2.

### Choosing the line

If N ≤ r then N + 2q² ≤ v since q ≥ 2. Assume N > r. By the point bound, for each x there exists a plane H avoiding x. The case in which every line lies in q + 1 planes was settled in Section 1. Among the remaining lines choose a line g for which k = k(g) is largest subject to k < q + 1.

For each x on g choose such an H and project from x. The point where g meets H has degree k, so there is a missing line l through that point. Section 2 gives k ≤ q − 1. Every y on l has d(y) = k(xy) ≤ q − 1, so maximality of k gives d(y) ≤ k. Each trace meets l once. We have obtained two bounds simultaneously at every point x on g.

> p(x) ≤ r − 2q,          p(x) ≤ (q + 1)k.     (4)

If k = q − 1, summing the first bound and using (1) yields

> N ≤ (q + 1)(r − 2q) − q(q − 1) = v − 2q².

If k ≤ q − 2, sum the second bound instead. Again by (1),

> N ≤ ((q + 1)² − q)k = rk ≤ r(q − 2) = v − 2q² − (2q + 3).

This proves the theorem. In particular the upper endpoint in the nonfull case requires k = q − 1 when N > r. No classification of equality cases is used.

---

## 4. Sharpness and scope

### The known example for prime powers

Here is a dimension-three verification of Jungnickel’s construction [1, Proposition 2.4]. In PG(3,q) view the affine part as a three-dimensional vector space over the field of order q. Keep the plane at infinity as a point set. Transpose two of its points in the list of lines internal to that plane alone. Leave all affine lines with their original points at infinity. Pair uniqueness is preserved, since precisely the pairs of points at infinity are covered by the permuted list.

Exactly 2q old lines at infinity contain one of the two points but not both. Each changed line retains q ≥ 2 points of its original line, so it cannot coincide with any old line. The two lists have r − 2q common lines.

Any other plane of the new design meets the plane at infinity in a new-design line and has q² affine points. Take an affine point u in it and independent vectors a and b representing two of its directions at infinity. By closure it contains the affine line through u in direction a, and through each of its q points the entire parallel to b. These q² points exhaust the affine part. It is therefore the translate by u of the span of a and b. All its old directions are forced by joining affine points, so its line at infinity is common to both lists. This reasoning works in characteristic two.

Conversely every common line gives all q translates of the corresponding affine plane, completed by that line. Including the plane at infinity gives N = 1 + q(r − 2q) = v − 2q². The classical design has N = v. The characterization in [1, Theorem 2.3] applies because r > q + 1 excludes the symmetric case.

### Relation to Part I and verification

For q = 7 this gives N = 400 or N ≤ 302, recovering [3]. The proof here replaces its numerical moment argument by (4). The Lean file Gap.lean proves Sections 1–3 directly from the design assumptions, including the projection witness and the q = 7 specialization. The construction and the classical characterization are outside that formalization. No conclusion about dimensions above three or the degree-57 Moore graph follows here.

### References

[1] D. Jungnickel. Characterizing Geometric Designs, II. Journal of Combinatorial Theory, Series A 118 (2011), 623–633. DOI 10.1016/j.jcta.2010.05.004. See §2, especially the question after Proposition 2.4.

[2] J. Doyen, X. Hubaut and M. Vandensavel. Ranks of incidence matrices of Steiner triple systems. Math. Z. 163 (1978), 251–259. Cited here via [1, Remark 2.7].

[3] Z. Zhang. A gap in the plane count of Steiner 2-(400,8,1) designs and the attainable bound 302. Study 253, Part I, working paper, 2026.

Research, formalization and writing assisted by ChatGPT. No peer review or claim of priority.
