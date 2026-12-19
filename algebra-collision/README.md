# 184　外部邻接唯一确定列 Gram 矩阵

**Exterior adjacency determines the column Gram matrix**

Zijia Zhang · CLXXXIV · 2026-12-19

[中文](papers/Collision_ZH.pdf) · [English](papers/Collision_EN.pdf) · [Lean](CollisionMain.lean) · [Log](build-log.txt) · [ZIP](Collision_Lean4.zip)

列 Gram 矩阵由 A 唯一决定。所有保留同一外部图的补全，任意两列的内积完全相同。这里没有假定中心行已经对齐。

The column Gram matrix is determined by A. For all completions retaining this exterior, every pair of columns has the same inner product. No alignment of center rows is assumed.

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
