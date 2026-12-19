# 138　无坐标的 407 上界

**A coordinate-free bound of 407**

Zijia Zhang · CXXXVIII · 2026-12-19

[中文](papers/Exclusion_ZH.pdf) · [English](papers/Exclusion_EN.pdf) · [Lean](ExclusionMain.lean) · [Log](build-log.txt) · [ZIP](Exclusion_Lean4.zip)

无需给局部平面附加任何坐标条件，M 至多有 407 个成员。这改进了第 120 篇在坐标条件下的 408 上界。一般分量的 441 上界仍需另行讨论。

The family M has at most 407 members without any coordinate hypothesis on the local plane. This improves the conditional 408 of Paper 120. The general bound of 441 for components is a separate question.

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
