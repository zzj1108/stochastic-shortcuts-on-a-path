# 161　任意紧交换中的一或八截面律

**The one-or-eight section law for a tight exchange**

Zijia Zhang · CLXI · 2026-12-19

[中文](papers/Sections_ZH.pdf) · [English](papers/Sections_EN.pdf) · [Lean](SectionsMain.lean) · [Log](build-log.txt) · [ZIP](Sections_Lean4.zip)

任意线都与 D 相交。若 y 属于 A，整条线包含于 D，否则恰有一个交点。因而仅由 D 即可恢复 A，且不需要中心饱和。

Every line meets D. If y belongs to A the whole line lies in D. Otherwise there is exactly one intersection point. Thus D recovers A without a saturation assumption.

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
