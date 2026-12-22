# 599　Local overlap of two colourings

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Sharing one rim vertex

Take two saturated pentagon models on the same degree-57 Moore graph with the same rim R. Choose colour i in the first and colour j in the second. Write K for the intersection of these rim classes and T for the intersection of the corresponding monochromatic blocks.

    K = Wᵢ ∩ W′ⱼ ,      T = Pᵢ ∩ P′ⱼ

> **If x belongs to K and has m neighbours in T then |K|≥3+4m. This constraint applies even when the monochromatic unions differ.**

Every rim vertex has two rim neighbours. Colour preservation puts both neighbours of x in K. Also all five rim neighbours of every point in T belong to K.

Each T neighbour of x supplies four further members of K. Two such sets cannot intersect without creating a quadrangle. Neither can meet a rim neighbour of x without creating a triangle.

## A walk proof and the reverse constraint

### Avoiding neighbourhood enumeration

Use the same letters for indicators. Each neighbour y sees x and, when y is in T, four more members of K. Thus

    A²K(x) ≥ 57+4AT(x) ,      AK(x) ≥ 2 .

Since A²K(x)+AK(x)=56+|K|, subtraction proves the result. Only adjacency and indicator inequalities are needed, allowing a direct summation proof in Lean.

### If a rim colour splits

Suppose one class in the first colouring meets two different classes in the second. Pick one vertex in each intersection with counts m₁ and m₂. The intersections are disjoint and total at most 55, so

    6+4(m₁+m₂) ≤ 55 ,      m₁+m₂ ≤ 12 .

Such a split is impossible if both retain at least seven common block neighbours.

### Verification

The theorem intersect in P599.lean checks the main bound. The two-intersection corollary is derived here and study 600 formalizes the case of equal unions.
