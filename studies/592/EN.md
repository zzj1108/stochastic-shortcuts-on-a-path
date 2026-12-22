# 592　Excluding the critical all-positive profile

Zijia Zhang　·　2026-12-23　·　Working paper, not peer reviewed. Directed by the author with research, proof and writing assistance from ChatGPT.

### The surviving arrangement

In the pentagon model of study 587 suppose all five deficits in the monochromatic counts are positive, with total D≤14. Each pair sum e must be at least five because 90≤15e+2D.

> **If all columns are deficient then D is at least 15. The same four weighted column pairs would otherwise have a total at most 1840 and at least 1844.**

The smallest deficit is at most two. If it were one, the other four would each be at least four, giving at least 17. Only (2,3,3,3,3) remains. Choose the deficit-two column as reference i.

### Upper bound

Let Kᵢⱼ sum the row weights of study 591. Using ‖gⱼ‖²=15δⱼ+D and summing that study yields

    Σⱼ Kᵢⱼ ≤ 5·20D+10(15δᵢ+D) = 1840 .

## Why a single pair must exceed 460

### Using both energy and frequency

For any other column j let d=fᵢ−fⱼ, s count nonzero rows and h count residues ±2. The pair sum five gives Σd²=125. Since |d|≤4 each square covers the support indicator plus three times the indicator of ±2.

    s+3h ≤ 125 ,     Kᵢⱼ = 3s+250−6h ≥ 5s

If Kᵢⱼ≤460 then 90≤s≤92. The exact weight gives h≥10 while the square bound gives h≤11. The frequency gap in study 590 excludes both options.

The four pairs therefore total at least 4·461, a contradiction. Further rounding is possible but unnecessary to obtain a full column.

### Verification

In P592.lean, budget, pay, pick and existsFull verify the total estimate, pair cost, profile selection and existence of a full column.
