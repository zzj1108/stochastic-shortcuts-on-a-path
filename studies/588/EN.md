# 588　The cost of a deficit beside a full column

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Using a column at capacity

Use the balanced colour-preserving pentagon of study 587. Let Q mark mixed vertices and fᵢ count colour i on mixed rows, zero elsewhere. Colour i has 110−δᵢ monochromatic points and D=Σδᵢ. A column i with δᵢ=0 is called full.

> **If j is deficient, write s for its disagreements with a full column. Then 90≤s≤10δⱼ+3D. At D≤14 at most two columns can be deficient, each by at least five.**

Write t=fᵢ and a=fⱼ. From Σt(t−1)=20δᵢ=0 and termwise nonnegativity, t is binary. Exactly D mixed rows have t zero, since Σt=2420 and ΣQ=2420+D.

### Mass on the missing rows

    Σa(1−t) = Σa−⟨a,t⟩ = 5δⱼ

This entire fivefold deficit must lie on the same D rows.

## Discounting repeated contributions

### A five-value check

Let u mark a≠t. Every row satisfies

    u ≤ (a−t)² − 3a(1−t) + 3(Q−t) .

Both sides vanish outside mixed rows. When t=1 use the integer square bound. On the remaining rows Q=1 and t=0. The right side for a from zero to four reads 3, 1, 1, 3, 7, dominating the required 0, 1, 1, 1, 1.

After summation the first term is 25δⱼ and the others total −15δⱼ+3D. The lower bound from study 587 now gives 10δⱼ≥90−3D.

### Boundary arithmetic

At D=14 the right side is 48 and integrality forces at least five. Three deficient columns would cost at least 15. At D=15 this argument permits three deficits of five.

### Verification

P588.lean checks the row and total inequalities and the deficit floor. Study 590 formalizes the column count.
