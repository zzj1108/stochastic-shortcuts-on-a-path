# 587　Centering column distances on mixed rows

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Columns from a pentagon

Mark a pentagon C in a degree-57 Moore graph. Split the 55 exterior neighbours of each core vertex equally into five colours and require rim edges to preserve colour. Each of the 2970 far vertices sees five rim vertices. Write Pᵢ for the far set seeing only colour i and Q for the indicator of mixed rows. Sets also denote indicators.

Let fᵢ count colour i on mixed rows and vanish elsewhere. Put δᵢ=110−|Pᵢ|, D=Σδᵢ and gᵢ=fᵢ−Q.

> **For distinct columns i,j with e=δᵢ+δⱼ positive, the number s of disagreements lies between 90 and 15e+2D. Thus for D≤14 every positive pair sum is at least five.**

### Moments from integrated paper XIII

    Σfᵢ = 2420+5δᵢ ,    Σfᵢ² = 2420+25δᵢ

    ⟨fᵢ,fⱼ⟩ = 2420  (i≠j) ,     Σᵢ fᵢ = 5Q

## Bounding disagreements in two metrics

### Choosing a centre

Summing the row equation gives ΣQ=2420+D. Since fᵢQ=fᵢ, expanding inner products gives

    ‖gᵢ‖² = 15δᵢ+D ,    ⟨gᵢ,gⱼ⟩ = D−5e  (i≠j) .

Every disagreement has at least one nonzero centered integer. Hence s≤‖gᵢ‖²+‖gⱼ‖². Directly using ‖fᵢ−fⱼ‖²=25e would give 100 at D=14 and e=4. Centering gives only 88.

### When the modular lower bound applies

Set d=fᵢ−fⱼ. The lemma modular in volume XIII gives Ad≡2d modulo five and |d|≤4. Positive e gives nonzero squared norm. The range identifies ordinary support with modular support, so study 581 applies.

### Verification

P587.lean derives the row count, diagonal moment and support bounds from Loose. The off-diagonal formula and integer corollary follow above.
