# 183　中心关联与外部邻接的传递恒等式

**Transfer between incidence and exterior adjacency**

Zijia Zhang · CLXXXIII · 2026-12-19

[中文](papers/TransferMap_ZH.pdf) · [English](papers/TransferMap_EN.pdf) · [Lean](TransferMapMain.lean) · [Log](build-log.txt) · [ZIP](TransferMap_Lean4.zip)

从任一中心行出发，每个外部点恰被覆盖一次。由此两个不同中心行之差给出 A 的一个非零左特征向量，特征值为负一。

Each center row covers every exterior vertex once. Subtracting any two distinct center rows gives a nonzero left eigenvector of A for eigenvalue minus one.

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
