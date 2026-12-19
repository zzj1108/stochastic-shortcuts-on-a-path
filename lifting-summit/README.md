# 150　57 度摩尔图中紧交换分量的 401 上界

**A bound of 401 for tight exchange components in degree-57 Moore graphs**

Zijia Zhang · CL · 2026-12-19

[中文](papers/Summit_ZH.pdf) · [English](papers/Summit_EN.pdf) · [Lean](SummitMain.lean) · [Log](build-log.txt) · [ZIP](Summit_Lean4.zip)

每个紧交换连通分量至多含 401 个独立集，无需附加局部坐标假设。该上界适用于全部中心度数。本结果没有断定等号可以达到。

Every connected component has at most 401 independent sets, without an additional coordinate hypothesis. This applies across all center degrees. No claim of attainment is made.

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
