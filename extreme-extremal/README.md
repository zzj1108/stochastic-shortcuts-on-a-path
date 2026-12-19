# 160　401 分量的原图判据与 399 界的等价条件

**An intrinsic test for 401 and the exact condition for a 399 bound**

Zijia Zhang · CLX · 2026-12-19

[中文](papers/Extremal_ZH.pdf) · [English](papers/Extremal_EN.pdf) · [Lean](ExtremalMain.lean) · [Log](build-log.txt) · [ZIP](Extremal_Lean4.zip)

每个分量至多有 399 个成员，或恰为有 400 片叶子的星形。后一情形存在当且仅当某个独立集通过第 155 篇的投影检验。恰好 400 已排除，401 的存在性仍未解决。

Every component has at most 399 vertices or is a star with 400 leaves. Such a star exists exactly when some independent 400-set passes the projection test of Paper 155. Size 400 is excluded. Existence at 401 remains open.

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
