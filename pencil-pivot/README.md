# 137　两点翻转向整条基线的传播

**Propagation of reversals from two pivots**

Zijia Zhang · CXXXVII · 2026-12-19

[中文](papers/Pivot_ZH.pdf) · [English](papers/Pivot_EN.pdf) · [Lean](PivotMain.lean) · [Log](build-log.txt) · [ZIP](Pivot_Lean4.zip)

若两个不同点对每个配对都允许翻转，则所有点对每个配对都允许翻转。第 136 篇的条件保证高重数点具有这个性质。

If each of two distinct pivots permits reversals for all matchings, then every point does. The conditions of Paper 136 supply this property at a pivot of high multiplicity.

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
