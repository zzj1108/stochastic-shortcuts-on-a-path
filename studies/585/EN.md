# 585　A neighbourhood census at weight ninety

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Partition by intersection numbers

Suppose a hypothetical degree-57 Moore graph admits Ad≡2d modulo five with support S of size 90. By study 584 a common scaling gives nonzero labels ±1. Write U for the indicator of S, R for this signed integer vector and p=AU.

> **Outside S exactly 955 points miss S, 2025 meet two supported vertices and 180 meet five. The last layer supplies 90 five-element sets on each sign.**

Off S the possible p are 0, 2, 3 and 5. Three signs cannot sum to zero modulo five. For p=2 they are opposite and for p=5 all signs coincide. All vertices in S have p=2.

### Two moments fix the census

Let nᵢ count p=i over the whole graph. Regularity and A²+A=56I+J give

    2n₂+5n₅ = 57·90 ,     4n₂+25n₅ = 56·90+90²−180 .

## Cycle squares and blocks of five

Solving gives n₅=180, n₂=2115 and n₀=955. Remove the internal points from n₂. Fix the 45 positive vertices and denote their induced cycle system by L.

### Which vertex witnesses each pair?

Pairs at distance one in L have no common neighbour. At distance two they already have their unique common neighbour inside S. Each remaining positive pair has a unique exterior witness, necessarily from the five-neighbour layer. Each positive block of five accounts for ten such pairs.

Removing a vertex and its four cycle neighbours at distances one and two leaves 40 partners, partitioned into ten groups of four. Hence there are 45·10/5=90 positive blocks. Opposite pairs correspond bijectively to exterior points of degree two into S, independently giving 45²=2025.

### Verification

P585.lean proves the intersection spectrum and all three counts. The block interpretation uses the common-neighbour argument above.
