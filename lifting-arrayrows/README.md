# 144　八类横截中的均匀出现次数

**Uniform frequencies across eight classes**

Zijia Zhang · CXLIV · 2026-12-19

[中文](papers/ArrayRows_ZH.pdf) · [English](papers/ArrayRows_EN.pdf) · [Lean](ArrayRowsMain.lean) · [Log](build-log.txt) · [ZIP](ArrayRows_Lean4.zip)

把每个外部顶点写成一行，每列记录它在对应类中的唯一邻点。八列中任意一列的每个点都恰好出现七次。结论不依赖构造时选择哪两列。

Represent an exterior vertex by a row whose entries are its unique neighbors in the indicated classes. In every one of the eight columns each point occurs exactly seven times, regardless of which columns generated the rows.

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
