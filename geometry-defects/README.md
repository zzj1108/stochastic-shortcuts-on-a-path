# 176　一个补全中不能混用点行与平面行

**Point and plane rows cannot mix in one completion**

Zijia Zhang · CLXXVI · 2026-12-19

[中文](papers/Defects_ZH.pdf) · [English](papers/Defects_EN.pdf) · [Lean](DefectsMain.lean) · [Log](build-log.txt) · [ZIP](Defects_Lean4.zip)

一个补全的全部 400 行必须同属一类。不同位置给出的行互异，且两两恰交一个外部标签。即使原图有紧邻集，也不能把一个新平面行与一个原点行同时装入补全。

All 400 rows of a completion have the same type. Distinct positions give different rows meeting in one exterior label. Even if tight neighbors exist, a new plane row cannot be combined with an original point row.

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
