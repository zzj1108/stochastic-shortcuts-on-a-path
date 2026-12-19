# 169　任意平面编号下的双重关联数

**Two incidence counts under arbitrary plane indexing**

Zijia Zhang · CLXIX · 2026-12-19

[中文](papers/Duality_ZH.pdf) · [English](papers/Duality_EN.pdf) · [Lean](DualityMain.lean) · [Log](build-log.txt) · [ZIP](Duality_Lean4.zip)

任一无重复的 400 项紧邻集编号自动穷尽全部邻集。每个原点在 57 个删点平面内，每个外部标签在八个加入集内。这两个数对任意编号不变。

Any injective list of 400 tight neighbors exhausts them. Each original point occurs in 57 deletion planes, and each exterior label in eight addition sets. Both counts are invariant under reindexing.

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
