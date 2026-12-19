# 170　保留外部图的点面替换

**Replacing points by planes while retaining the exterior graph**

Zijia Zhang · CLXX · 2026-12-19

[中文](papers/ReverseGraph_ZH.pdf) · [English](papers/ReverseGraph_EN.pdf) · [Lean](ReverseGraphMain.lean) · [Log](build-log.txt) · [ZIP](ReverseGraph_Lean4.zip)

把编号 i 的邻域替换为 Aᵢ，反向关联同步更新，保留所有外部边。这给出无自环的无向图。原来的 400 个位置仍组成独立集，外部诱导子图逐边不变。

Replace the neighborhood of index i by Aᵢ, update reverse incidence and keep all exterior edges. This gives a simple undirected graph. The 400 positions are still independent and the induced exterior graph is unchanged edge by edge.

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
