# 141　七条过点线确定的缺线

**A missing line determined by seven incidences**

Zijia Zhang · CXLI · 2026-12-19

[中文](papers/Vacancy_ZH.pdf) · [English](papers/Vacancy_EN.pdf) · [Lean](VacancyMain.lean) · [Log](build-log.txt) · [ZIP](Vacancy_Lean4.zip)

若局部点 y 恰好在七条线上，则 y 与所有未同它共线的其他点构成一个八点集，恰与每条旧线相交一次。这个结论不要求 L 恰有 55 个成员。

If y is on precisely seven lines, then y and all other points not yet collinear with it form an eight-point set meeting every old line exactly once. The family need not have size 55.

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
