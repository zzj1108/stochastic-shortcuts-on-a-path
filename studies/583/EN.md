# 583　A gap in the residue frequencies

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Small supports restrict mixing

On a degree-57 Moore graph with A²+A=56I+J take Ad≡2d modulo five. Let U mark nonzero residues, and let R and T record the signs at ±1 and ±2 respectively, zero elsewhere. Write H=T², s=ΣU, h=ΣH and j=ΣT.

> **The frequency h satisfies the inequality below. In particular if s≤98 then h≤6 or h≥30. Applying the same result to 2d also restricts the frequency s−h of the other pair.**

    (232−2s)h + j² ≤ 2s+h²

### Only sparse neighbourhoods need inspection

Put p=AU, k=AH and b=AT. At every point

    6k − 2k(p+U) ≤ 2(U−H) + k²−b² .

For p+U≥3 the left side is nonpositive. The case k=0 is immediate. Any remaining exterior point sees at most two nonzero neighbours whose sum must vanish modulo five. It sees an opposite pair ±2, so k=2 and b=0.

## Summing the local deficit

The remaining supported case has p=k=1. Its unique nonzero neighbour carries ±2, forcing the centre to carry ±1. The term 2(U−H) covers the left side exactly.

### Mixed two-step walks

Apply the matrix identity to H and U, using UH=H. This gives

    Σ(kp+Uk) = (56+s)h ,      Σk = 57h .

H and T both have squared norm h. Subtract their two walk energies to obtain

    Σ(k²−b²) = h²−j² − ⟨H,AH⟩ + ⟨T,AT⟩ .

On every edge T(x)T(y)≤H(x)H(y), so the last two terms sum to a nonpositive number. Substitution proves the result. For s≤98 we need h²−36h+196≥0, strictly violated on the integer interval from 7 through 29.

### Verification

The lemmas localCap, crossWalk, dominance and rare in P583.lean prove the general inequality. The gap is an integer consequence.
