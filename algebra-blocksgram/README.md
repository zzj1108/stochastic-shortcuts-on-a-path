# 182　中心邻域矩阵与 56 倍内积

**The central Gram matrix and the factor 56**

Zijia Zhang · CLXXXII · 2026-12-19

[中文](papers/BlocksGram_ZH.pdf) · [English](papers/BlocksGram_EN.pdf) · [Lean](BlocksGramMain.lean) · [Log](build-log.txt) · [ZIP](BlocksGram_Lean4.zip)

中心行的 Gram 矩阵与外部图的具体选取无关。去掉常向量方向后，行组合的平方长度恰为系数平方长度的 56 倍。特别地，400 行线性无关。

The central Gram matrix is independent of the exterior realization. For coefficients summing to zero, the squared length of the row combination is 56 times the squared coefficient norm. In particular all 400 rows are independent.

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
