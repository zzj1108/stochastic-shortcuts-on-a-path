# 151　五十七邻集情形的 399 上界

**A bound of 399 in the 57-neighbor case**

Zijia Zhang · CLI · 2026-12-19

[中文](papers/Frontier_ZH.pdf) · [English](papers/Frontier_EN.pdf) · [Lean](FrontierMain.lean) · [Log](build-log.txt) · [ZIP](Frontier_Lean4.zip)

这种中心下 M 至多有 399 个成员。证明把第 150 篇分支矛盾的起点从 344 个带标号分支降至 342 个，不要求局部坐标。

Under this center condition M has at most 399 members. The contradiction of Paper 150 now starts at 342 labeled arms instead of 344. No local coordinates are assumed.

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
