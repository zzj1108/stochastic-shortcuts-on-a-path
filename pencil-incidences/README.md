# 131　稀疏线族中的两种关联计数

**Two incidence bounds for sparse line families**

Zijia Zhang · CXXXI · 2026-12-19

[中文](papers/Incidences_ZH.pdf) · [English](papers/Incidences_EN.pdf) · [Lean](IncidencesMain.lean) · [Log](build-log.txt) · [ZIP](Incidences_Lean4.zip)

在任意有限点线系统中，若两点至多共一线且两线至多交于一点，则选取至多 24 条线时，至少落在其中七条线上的点至多四个。选取至多九条线时，至少落在其中四条线上的点至多六个。

In a finite incidence system with at most one line per pair of points and at most one point per pair of lines, at most four points meet seven or more of 24 selected lines. At most six points meet four or more of nine selected lines. Both bounds allow fewer selected lines.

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
