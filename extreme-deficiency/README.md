# 159　删点重数的二阶矩与 320 度界

**Deletion moments and a degree bound of 320 off saturation**

Zijia Zhang · CLIX · 2026-12-19

[中文](papers/Deficiency_ZH.pdf) · [English](papers/Deficiency_EN.pdf) · [Lean](DeficiencyMain.lean) · [Log](build-log.txt) · [ZIP](Deficiency_Lean4.zip)

紧交换度数至多为 320 或恰为 400。与第 153 篇相比，排除了 321 至 342 的所有整数。对每个点，删点重数至多为 45 或恰为 57。

The tight degree is at most 320 or exactly 400. This removes all integers from 321 through 342 left by Paper 153. At each point the deletion count is at most 45 or exactly 57.

## 核验 · Reproduction

Lean 4.19.0 and Mathlib v4.19.0. Extract the archive and enter its top directory. The Python check illustrates the argument independently of Lean.

```sh
sha256sum -c SHA256SUMS
lake exe cache get Mathlib.Analysis.SpecialFunctions.Integrals
lake env python3 verify.py --jobs 3 --build-dir .proof
diff build-log.txt .proof/build-log.txt
python3 checks/check.py | diff checks/output.txt -
```

研究工作稿，未经同行评审。ChatGPT 协助推导、形式化和写作。Working manuscript with AI assistance. No priority claim.
