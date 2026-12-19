# 147　两条缺线的同时提升与 441 取等的排除

**Simultaneous lifting rules out equality at 441**

Zijia Zhang · CXLVII · 2026-12-19

[中文](papers/DoubleLift_ZH.pdf) · [English](papers/DoubleLift_EN.pdf) · [Lean](DoubleLiftMain.lean) · [Log](build-log.txt) · [ZIP](DoubleLift_Lean4.zip)

任意共同删点的 55 个紧邻集都能同时补入两个新的紧邻集，分别实现第 140 篇的两条缺线。因此紧交换图不存在大小为 441 的连通分量。

Any family of 55 tight neighbors with a common deletion admits two distinct new tight neighbors realizing the two missing traces of Paper 140. Consequently no component of the tight exchange graph has size 441.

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
