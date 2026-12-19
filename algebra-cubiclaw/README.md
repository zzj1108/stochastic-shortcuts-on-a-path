# 185　剩余关系的邻接递推

**Adjacency recurrence for the residual relation**

Zijia Zhang · CLXXXV · 2026-12-19

[中文](papers/CubicLaw_ZH.pdf) · [English](papers/CubicLaw_EN.pdf) · [Lean](CubicLawMain.lean) · [Log](build-log.txt) · [ZIP](CubicLaw_Lean4.zip)

每个外部点对的四种关系互斥且穷尽。若终点在第二层，它有八个邻点属于起点的剩余层。若终点也在剩余层，该数为七。

The four relations partition all exterior pairs. An endpoint in the second layer has eight neighbors in the residual layer of the root. An endpoint in the residual layer has seven such neighbors.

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
