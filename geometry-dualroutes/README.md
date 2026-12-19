# 172　外部点对的中心公共邻点数不变

**Preservation of central common neighbors for exterior pairs**

Zijia Zhang · CLXXII · 2026-12-19

[中文](papers/DualRoutes_ZH.pdf) · [English](papers/DualRoutes_EN.pdf) · [Lean](DualRoutesMain.lean) · [Log](build-log.txt) · [ZIP](DualRoutes_Lean4.zip)

两次计数完全相同，且只可能为零或一。等价地，两条不同线相交当且仅当存在同时包含它们的删点平面，此平面存在时唯一。

The two counts agree and are either zero or one. Equivalently, two distinct lines meet exactly when a deletion plane contains both, and that plane is then unique.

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
