# 594　Recognizing monochromatic vertices by degree

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Forgetting the names of colours

Take the 550-point endpoint of study 593. Write C, R and F for the core, rim and far indicators. Let B be the union of the five monochromatic blocks Pᵢ and Q=F−B the rainbow far set. Here R denotes the rim indicator.

> **At every vertex the number of neighbours in B determines membership in B. A residue of two modulo five means membership, while every other vertex has residue zero.**

Define w by APⱼ on Pⱼ, by AP₀−1 on Q, and by zero on the core and rim. The column differences of volume XIII give APⱼ+3 for each of the other four colours on Pⱼ. On Q all five APᵢ agree, so reference colour zero is immaterial.

    AB = 7B + 5F + 5w + 10R

## Checking the layers and recovering membership

### Four vertex types

At a monochromatic point the five terms total 5w+12. At a rainbow point the total is 5w+5. A rim point sees ten vertices in its own block and none in other blocks. A core vertex has no far neighbour. These cases give the formula on the first page.

Since B is binary, AB≡2B modulo five recovers B. This supplies a rejection test without comparing colour labels. A candidate set whose degree residue disagrees with membership at even one point cannot arise from a saturated colouring.

### The far degree equation

Use AC=2C+R and AR=50C−3R+5 in F=1−C−R to get

    AF = 52F+54R .

Thus a rim point sees 54 far vertices and a far point has internal degree 52. The next study applies adjacency to AB again.

### Verification

P594.lean checks both vector equations and the pointwise decoder. The modular test is only necessary.
