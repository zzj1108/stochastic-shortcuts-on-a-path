# 146　从七重局部点到完整的 400 点独立集

**Lifting a sevenfold point to an independent 400-set**

Zijia Zhang · CXLVI · 2026-12-19

[中文](papers/Lift_ZH.pdf) · [English](papers/Lift_EN.pdf) · [Lean](LiftMain.lean) · [Log](build-log.txt) · [ZIP](Lift_Lean4.zip)

存在一个不在 L 中的 400 点独立集 B，恰与 C 交换 57 个点，删去 x，且在 x 的邻域中恰好留下 P。整个构造不需要局部坐标。

There is an independent 400-set B outside L exchanging exactly 57 points with C, omitting x and having trace precisely P on the neighborhood of x. No local coordinates enter the construction.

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
