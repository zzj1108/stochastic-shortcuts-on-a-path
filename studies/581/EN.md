# 581　A support bound of ninety modulo five

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Separating the four nonzero residues

Let A be adjacency of a hypothetical degree-57 Moore graph of diameter two. It has 3250 vertices and A²+A=56I+J, where J is the all-ones matrix. We use integer lifts throughout.

> **If Ad≡2d modulo five and d is nonzero modulo five, its support has size s at least 90. In fact 5s(s−90)≥3(i²+j²), where i and j are the two frequency differences within opposite residue pairs.**

Let U indicate the modular support. Write 1 and −1 in R at residues 1 and −1, and in T at residues 2 and −2. All other entries vanish. Thus R²+T²=U pointwise. Put i=ΣR and j=ΣT.

### Constraints in one neighbourhood

At a vertex put p=AU, a=AR and b=AT. They satisfy

    |a| + |b| ≤ p ,     p ≡ a+b   (mod 2)

    a+2b ≡ 2(R+2T)   (mod 5) .

The first line counts one signed unit per supported neighbour. The second reduces the eigen-equation. The 58 bound in draft 577 used another nonzero entry in each root branch. We retain the signs and counts in every neighbourhood.

## The local inequality and its sum

Define the following local remainder. The unsummed letters R, T and U refer to the vertex under consideration.

    L = 5(p²+Up) − 10p − 3(a²+b²+Ra+Tb) + 8U .

On the support a²+b²≤p² and Ra+Tb≤p, giving L≥2(p−2)². Outside, p≥5 gives L≥2p(p−5). Smaller counts require the congruence.

    p              0          1          2          3          4

    max(a²+b²)       0          —          0          5         10

For p=3, three nonzero residues summing to zero have a repeated value and a third cancelling the pair. For p=4 the four cannot all coincide, bounding the squared sum by ten. The table gives L≥0 throughout.

### Global identity

For any integral vector v the matrix equation gives

    ‖Av‖² + ⟨v,Av⟩ = 56‖v‖² + (Σv)² .

Apply this to U, R and T and use Σp=57s. The sum of L is 5s²−450s−3(i²+j²). Its nonnegativity proves the claim without any marked pentagon or colouring.

### Verification

Code.valid, account and minimum in P581.lean prove the remainder, sum and bound from the graph axioms and modular condition. Attainment is open here.
