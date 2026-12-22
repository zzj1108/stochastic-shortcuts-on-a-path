# 586　An integral lift of modular equality

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Two disjoint supports

Assume Ad≡2d modulo five on a degree-57 Moore graph at weight 90. Normalize as in study 584 and use a ternary representative R, with U=R². Study 582 gives ΣR=0 and AR=2R on its support.

> **The vector Z=(AR−2R)/5 is ternary and disjoint from R, with 90 vertices of each sign. It satisfies a second integral equation. Thus a modular equality case specifies two real eigenvectors at once.**

    AR = 2R+5Z ,        AZ = 10R−3Z

Off support AR is divisible by five and bounded in absolute value by AU. By study 585 it can be nonzero only at AU=5, where all five signs agree. Thus Z² indicates precisely that layer.

## Reverse tests and spectral splitting

### Deriving the second equation

Summing the first equation gives ΣZ=0. Substitution into A²R+AR=56R gives 3AR+5AZ=56R. Eliminating AR proves the second equation. Only balance of R and the first equation are needed for this step, even for general integer vectors.

Disjointness and symmetry give 5‖Z‖²=⟨AR,Z⟩=⟨R,AZ⟩=10‖R‖². For any such disjoint ternary pair with R nonzero, the first equation recovers the modular condition, so the union has at least 270 vertices.

### Eigenvectors for direct checks

    A(2R+Z) = 7(2R+Z) ,     A(R−Z) = −8(R−Z)

On the support of Z, opposite-sign Z neighbours outnumber same-sign neighbours by three. A block decomposition as in study 585 must also pass this adjacency test.

### Verification

P586.lean checks the lift, reverse equation and norm ratio. The eigenvectors and degree difference follow by substitution.
