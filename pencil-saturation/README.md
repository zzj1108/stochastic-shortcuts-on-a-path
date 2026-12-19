# 139　441 取等的两层饱和条件

**Layer saturation at equality in the 441 bound**

Zijia Zhang · CXXXIX · 2026-12-19

[中文](papers/Saturation_ZH.pdf) · [English](papers/Saturation_EN.pdf) · [Lean](SaturationMain.lean) · [Log](build-log.txt) · [ZIP](Saturation_Lean4.zip)

若 M 有 441 个成员，则中心恰有 55 个邻集，它们共同删去一点。每个邻集贡献七个分支，合并后恰有 385 个不同成员。

If M has 441 members, the center has exactly 55 neighbors sharing a deleted point. Each contributes seven next steps and their union has exactly 385 distinct members.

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
