# 162　封闭的 57 点集自动满足截面律

**Closed sets of 57 points satisfy the section law**

Zijia Zhang · CLXII · 2026-12-19

[中文](papers/Crossing_ZH.pdf) · [English](papers/Crossing_EN.pdf) · [Lean](CrossingMain.lean) · [Log](build-log.txt) · [ZIP](Crossing_Lean4.zip)

每个紧交换的删点集封闭。反过来，每个这样的闭集包含 57 条线，所有其余线恰交它一点。由此排除与闭集不相交的外部线。

Every tight deletion is closed. Conversely every such closed set contains 57 lines, and all other lines meet it exactly once. In particular no exterior line avoids the closed set.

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
