# 593　The 536 threshold for a balanced pentagon

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### Graph and colouring hypotheses

Take a hypothetical degree-57 diameter-two Moore graph. Its symmetric binary adjacency A has order 3250, zero diagonal, row sum 57 and A²+A=56I+J. Mark a pentagon C. Rim vertices have one core neighbour and far vertices have none.

Divide the 55 rim neighbours of each core vertex equally into five colours, eleven per colour. Require edges within the rim to preserve colour. Each far vertex has five rim neighbours. Let M count the far vertices seeing only one colour.

> **Under these assumptions either M≤535 or M=550. In the latter case each colour has exactly 110 monochromatic points. All 2420 remaining far vertices see each colour once. The five monochromatic blocks have equal internal edge counts, at most 14 each.**

## From local data to deficits

### No extra assumptions in the vector model

Let Wᵢ mark rim colour i, Pᵢ the corresponding monochromatic far vertices and Q the remaining far vertices. Take fᵢ=AWᵢ on Q and zero elsewhere. FromRim.build in volume XIII derives

    AWᵢ = 11C + 2Wᵢ + 5Pᵢ + fᵢ ,     Σᵢ fᵢ = 5Q .

Set δᵢ=110−|Pᵢ|. Two-step counts give Σfᵢ(fᵢ−1)=20δᵢ, proving nonnegativity. If M≥536 then D=Σδᵢ=550−M≤14.

### Combining the branches

Without a full column, study 587 forces each pair sum to be at least five. Study 592 proves that the remaining arrangement makes a lower bound on four pair weights exceed their upper bound. A full column exists.

With one full column, study 588 allows at most two deficient ones. Studies 589 and 590 exclude two by exact row counts and a frequency gap. Four full columns force fᵢ=Q.

## Consequences and verification entry points

### Converting directed counts

In the restored model, sizes in volume XIII gives |Pᵢ|=110 and |Q|=2420. Summing the five sizes gives M=550. Put Eᵢ=⟨Pᵢ,APᵢ⟩. The earlier block inner products make Eᵢ independent of colour and give

    Eᵢ ≤ 28 ,      Eᵢ ≡ 0  (mod 2) .

Every undirected edge contributes twice to the inner product, giving at most 14 internal edges per block.

### Scope of the proof

In P593.lean, S593.from536 proves all endpoint conclusions from FromRim.LocalData and M≥536. The theorem dichotomy isolates the alternative. The supplement includes source for the model and preceding modules.

Compared with the threshold 542 in volume XIII, this excludes 536 through 541 as well. We do not prove attainability of 535, availability of such a colouring on every pentagon, or a universal lower bound of 536.
