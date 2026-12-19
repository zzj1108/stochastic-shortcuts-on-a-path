# 171　替换后的正则性与双重覆盖

**Regularity and double coverage after plane replacement**

Zijia Zhang · CLXXI · 2026-12-19

[中文](papers/DualDegree_ZH.pdf) · [English](papers/DualDegree_EN.pdf) · [Lean](DualDegreeMain.lean) · [Log](build-log.txt) · [ZIP](DualDegree_Lean4.zip)

新图仍为 57 正则。集合 S 的 50 条线对每个删点平面也恰好命中一次，即其中恰有一条线完全包含于该平面。

The new graph is again 57-regular. The 50 lines of S also hit every deletion plane exactly once, meaning exactly one line of S lies entirely in that plane.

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
