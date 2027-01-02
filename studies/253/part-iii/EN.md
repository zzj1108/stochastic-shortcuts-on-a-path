# A sharp gap in hyperplane counts for the parameters of PG(n,q)

Zijia Zhang   ·   Study 253, Part III   ·   Finite geometry and combinatorial designs

## 1   The question and the theorem

After Proposition 2.4 of [1], Jungnickel asks whether the nonclassical point-line designs constructed there have as many hyperplanes as possible. We prove the required upper bound for every integer $q\ge 2$ and every dimension $n\ge 3$ whenever a design with the prescribed parameters exists.

Write $v_i=1+q+\cdots +q^i$. On $v_n$ points take lines of size $q+1$ such that each pair of distinct points lies on exactly one line. A set is closed if it contains the whole line joining any two of its distinct points. A hyperplane is a closed set of size $v_{n-1}$. Let $N$ count all hyperplanes.

### Theorem 1   The gap in all dimensions

$$
N=v_n\quad\text{or}\quad N+2q^{n-1}\le v_n.
$$

For a prime power $q$, Theorem 2.3 of [1] characterizes equality at the first endpoint. Symmetric designs are excluded since replication exceeds line size. Proposition 2.4 of [1] attains the second endpoint. Thus the maximum over designs not isomorphic to the classical point-line design is exactly $v_n-2q^{n-1}$. The answer for $q=2$ was already known, as noted in Remark 2.7 of [1].

### Plan of proof

Induct inside each hyperplane. Above the second endpoint all these smaller designs must have as many hyperplanes as points. If the traces from a point still omit a section, the omission produces a noncollinear set that limits the number of hyperplanes through the point. Incidence counting forces one point with no missing trace. We then use triples to propagate this property to every point.

Section 4 recalls the three-dimensional base case from [2]. The induction uses incidence counts throughout and requires no choice of projective coordinates in a section. Section 6 gives a descent result at the second endpoint.

---

## 2   Sections and extensions

In dimension $d$, put $v=v_d$, $r=v_{d-1}$ and, for $d\ge 2$, $s=v_{d-2}$. Then $v=qr+1$ and $r=qs+1$. Lines through a point partition the other points into sets of size $q$, so there are $r$ such lines. Joining a point outside a hyperplane $H$ to each point of $H$ uses all of them. Every line not contained in $H$ therefore meets it exactly once.

Two distinct hyperplanes $H,K$ intersect in a closed set of size $s$. From any point of $K$ outside $H$, the $s$ lines in $K$ meet $H$ in distinct points and exhaust the intersection. Call this intersection the trace of $K$ on $H$. Write $N_H$ for the number of all closed sets of size $s$ in $H$.

### At most q extensions of a given trace

Fix such a set in $H$. Distinct hyperplanes cutting it out are disjoint outside $H$, since their intersection has only $s$ points. Each extension uses $r-s=q^{d-1}$ of the $q^d$ exterior points. Consequently

$$
N\le 1+qN_H.\qquad(1)
$$

The same argument applies to hyperplanes through a specified point of $H$. Write $p(x)$ for the number through $x$. Induction on dimension, starting with singleton hyperplanes in dimension one, yields $N\le v$ and $p(x)\le r$. Indeed, if $x$ lies in $H$, at most $s$ internal hyperplanes through $x$ extend in at most $q$ ways each, besides $H$ itself. A point on no hyperplane satisfies the bound trivially.

### Counts at the full value

If $N=v$, the identity $\sum _x p(x)=Nr$ forces $p(x)=r$ at every point. For a line $b$ and a family $F$ of hyperplanes, let $p_F(y)$ count members through $y$ and let $k_F(b)$ count members containing $b$. Intersecting each member with the line gives

$$
\sum _{y\in b}p_F(y)=|F|+q k_F(b).\qquad(2)
$$

Taking all hyperplanes shows that a line, or a pair of distinct points, lies on $s$ hyperplanes. Now take all hyperplanes through a point off the line. For $d\ge 3$ the number containing both the point and the line is $v_{d-3}$. Thus in a full design of dimension at least three any set of at most three points lies in a hyperplane.

---

## 3   Hyperplanes meeting a set once

Suppose a design of dimension $d\ge 3$ has the full number of hyperplanes. Let $T$ consist of $q+1$ points not all on one line. If every member of a family $G$ of hyperplanes meets $T$ in exactly one point, then

$$
|G|+2q^{d-1}\le v_d.\qquad(3)
$$

Set $s=v_{d-1}$, $t=v_{d-2}$, $u=v_{d-3}$ and $D=t-u=q^{d-2}$. By Section 2 the numbers of hyperplanes through a point, two distinct points and three noncollinear points are respectively $s,t,u$.

### A line with three points of T, or order two

Choose a line $b$ with $m\ge 3$ points of $T$. For $q=2$ choose any secant instead, so $m=2$. In both cases $m\le q$. Write $a=q+1-m$. Every member of $G$ meets $b$ exactly once.

For $y\in b\cap T$ choose a point $z$ of $T$ off $b$. Among hyperplanes through $y$ we must exclude those containing $b$ and those containing $z$. Both families have size $t$ and their intersection has size $u$. Hence $p_G(y)\le s-2t+u=(q-1)D$.

For a point $y$ on $b$ outside $T$, the unique intersection with $T$ must be one of the $a$ points off $b$. For each candidate, exactly $t-u=D$ hyperplanes contain it and $y$ but not $b$. Summing along $b$ gives

$$
|G|\le [m(q-1)+a^2]D\le (q^2-q+1)D.
$$

The difference of the coefficients in the last inequality is $(m-3)(q-m)$, also zero when $q=m=2$. Now $v_d=(q^2+q+1)D+u$ gives (3).

### No three collinear and q at least three

Fix $y\in T$ and choose three other points of $T$. For each of them the hyperplanes through that point and $y$ form a family of size $t$. Each pair of families meets in $u$ members. Their union has size at least $3t-3u=3D$, and all these members are forbidden. Sum over $T$ to get $|G|\le (q+1)(s-3D)$. This is below the allowed bound in (3) by $3D+1-t$. Indeed $t=u+D=qu+1$ implies $u\le D$, so $t\le 2D$.

---

## 4   The three-dimensional base case

Here $n=3$, $r=q^2+q+1$ and $v=qr+1$. A hyperplane is a projective plane. A point off a line in that plane uses all its $q+1$ internal lines to reach the points of the line. Write $k(g)$ for the number of planes on a line $g$. Each requires $q^2$ points off $g$, so $k(g)\le q+1$.

If $N\le r$ we are done. If every line lies in $q+1$ planes, fix a plane through any point and count other planes by their intersection lines. This gives $p(x)=r$ everywhere and hence $N=v$. Otherwise assume $N>r$ and choose a line $g$ maximizing $k=k(g)$ among lines with $k(g)<q+1$.

### A missing trace line

For any $x$ on $g$ take a plane $H$ avoiding $x$ and project from $x$ to $H$. Each plane through $x$ is determined by its trace line. The number of trace lines through $y\in H$ is $k(xy)$. Through the intersection of $g$ with $H$ there is a line $b$ missing from the traces.

Let $S$ consist of $x$ and the points projecting onto $b$. Then $|S|=r$. It is not closed, since otherwise $b$ would occur. A line $j$ witnessing failure of closure has two points inside and a point outside $S$. It avoids $x$ and projects injectively. Its image $T$ has $q+1$ points, at least two on $b$ and at least one off $b$. No plane through $x$ contains $j$. Thus every trace line meets $T$ once.

### Summing along the chosen line

There are at most $r-2q$ lines meeting $T$ once. For a secant with $m\ge 3$ points of $T$ the argument of Section 3 gives $m(q-1)+(q+1-m)^2$ as an upper bound. With no three collinear, each point of $T$ lies on $q$ secants, giving at most $q+1$ tangents. Thus $p(x)\le r-2q$.

Return to the specific line $b$. Each of its points in $T$ is on at least two secants. From any other point of $b$ there are at most $q-1$ possible targets off $b$. The trace degrees along $b$ are therefore at most $q-1$ and hence at most $k$ by maximality. Thus $k\le q-1$ and $p(x)\le (q+1)k$.

Use (2) on $g$. If $k=q-1$ then $N\le (q+1)(r-2q)-q(q-1)=v-2q^2$. If $k\le q-2$ then $N\le rk\le r(q-2)<v-2q^2$.

---

## 5   A missing trace at a point

Let $n\ge 4$, $v=v_n$, $r=v_{n-1}$ and $s=v_{n-2}$. Assume $N>r$ and that every hyperplane has exactly $r$ internal hyperplanes. For a point $x$ choose a hyperplane $H$ avoiding it. Let $f(z)$ be the intersection of $xz$ with $H$ for $z\ne x$. If $A$ is a hyperplane through $x$, closure gives

$$
z\in A\quad\iff \quad f(z)\in H\cap A.
$$

Distinct such $A$ have distinct traces. If $p(x)<r$, an internal hyperplane $B$ of $H$ is missing. Let $S$ consist of $x$ and all points projecting into $B$. Each fiber has size $q$, so $|S|=1+qs=r$. If $S$ were closed it would be a hyperplane with trace $B$.

Choose a line $j$ with at least two points in $S$ and at least one outside it. Since $S$ is a union of whole lines through $x$, the line $j$ avoids $x$. Two points with the same projection would lie on a line through $x$, so projection is injective on $j$. Put $T=f(j)$. Its $q+1$ points cannot be collinear since at least two belong to $B$ and at least one does not.

### Why no hyperplane contains both x and j

Suppose such an $A$ exists. Write $C=H\cap A$. This is an internal hyperplane of both $H$ and $A$, distinct from $B$. Intersecting inside $H$ shows that $C\cap B$ is an internal hyperplane of $C$.

Project inside $A$ from $x$ to $C$. Since $A$ is full, exactly $s$ internal hyperplanes pass through $x$. Their traces are distinct and $C$ has at most $s$ internal hyperplanes. Thus some internal hyperplane $M$ of $A$ through $x$ has $M\cap C=B\cap C$.

For each $z\in j$ the projection $f(z)$ belongs to $C$. Consequently $z\in M$ if and only if $f(z)\in B$, equivalently $z\in S$. This contradicts closure of $M$, since it contains two points of $j$ but not the whole line.

### Two consequences of the same witness

Every hyperplane through $x$ meets $j$ exactly once. Its trace meets $T$ exactly once, so (3) inside $H$ gives $p(x)+2q^{n-2}\le r$. Moreover, any two distinct points of $j$ together with $x$ form a triple contained in no hyperplane.

---

## 6   Induction and descent at equality

Suppose Theorem 1 holds in dimension $n-1$ and consider a design of dimension $n\ge 4$. Write $v=v_n$ and $r=v_{n-1}$. If $N>v-2q^{n-1}$ then (1) gives $N_H>r-2q^{n-2}$ for each hyperplane $H$, and induction gives $N_H=r$. Also $v-2q^{n-1}=r+(q-2)q^{n-1}$, so $N>r$. Section 5 applies.

### Finding the first point of full degree

More generally, suppose $N\ge v-2q^{n-1}$, $N>r$ and every internal design is full. Then

$$
\sum _x p(x)=Nr\ge v(r-2q^{n-2})+2q^{n-2}.
$$

The last term is positive. Some $w$ satisfies $p(w)>r-2q^{n-2}$, so Section 5 forces $p(w)=r$. Choose a hyperplane $J$ avoiding $w$. Projection from $w$ now realizes every one of the $r$ internal hyperplanes of $J$ as a trace.

### From one point to all triples

Take any three points, omit $w$ if present and project the rest to $J$. There are at most three image points. Since $J$ is full and has dimension at least three, Section 2 puts all of them in one internal hyperplane. The corresponding hyperplane through $w$ contains the entire original triple.

Thus the obstruction at the end of Section 5 cannot occur at any point. Every point has degree $r$ and $Nr=vr$, proving Theorem 1. The separate base case is essential since three points projected to a projective plane need not be collinear.

### Theorem 2   Descent at equality

If $q\ge 3$, $n\ge 4$ and $N=v-2q^{n-1}$, some hyperplane $H$ has $N_H=r-2q^{n-2}$. For every exterior point, each internal hyperplane of $H$ is the trace of exactly one hyperplane through that point.

Indeed, we still have $N>r$. If every internal design were full, the preceding argument would force $N=v$. Choose a non-full $H$. The bound in one lower dimension and (1) must both be equalities. Each trace has exactly $q$ extensions, disjoint outside $H$ and covering its exterior. Iteration reaches dimension three. For $q=2$ the second endpoint equals $r$ and we do not assert this descent.

---

## 7   Sharpness and scope

For a prime power $q$, choose a plane in the hyperplane at infinity of classical projective space. Transpose two of its points in the list of lines internal to that plane only, as in Proposition 2.4 of [1]. Each pair still has a unique line, since pairs inside the plane and all remaining pairs retain unique coverage separately.

### Which hyperplanes survive

Exactly $2q$ old lines in the plane contain just one of the chosen points. Each altered line shares $q\ge 2$ points with the old one but differs from it, so cannot be any old line. A classical hyperplane cutting out one of the altered old lines loses closure. The others remain closed. Exactly $q^{n-2}$ classical hyperplanes contain a specified line in the plane without containing the plane. The loss is therefore $2q^{n-1}$.

There are no new hyperplanes. The hyperplane at infinity remains closed. Any other hyperplane has $q^{n-1}$ affine points and $v_{n-2}$ points at infinity. Every one of those directions preserves its affine part under translation by all vectors in that direction, since affine lines are unchanged. They span a vector space of dimension at least $n-1$ and a translation orbit has at most $q^{n-1}$ points. The affine part is therefore an affine hyperplane with exactly the given directions. The full point set was a classical hyperplane.

### Verification and limitations

Lean proves Theorems 1 and 2 and the explicit non-full bound for arbitrary $n\ge 3$ from the incidence axioms. The isomorphism characterization and the known example are cited results outside the formalization. The accompanying program checks nine prime-field cases. For $q=3$, the second endpoints in dimensions five, four and three are 202, 67 and 22. The program checks unique joins pair by pair and tests the old hyperplanes for closure. Completeness of this enumeration uses the affine argument above.

The results neither classify all extremizers nor decide the existence of a degree-57 Moore graph. This working paper has not undergone peer review. No priority claim is made. ChatGPT assisted with research, formalization and writing.

### References

[1] D. Jungnickel, Characterizing Geometric Designs, II. J. Combin. Theory Ser. A 118 (2011), 623–633. DOI 10.1016/j.jcta.2010.05.004. See Section 2.

[2] Z. Zhang, A sharp gap in the plane count for the parameters of PG(3,q). Study 253, Part II, working paper, 2027.
