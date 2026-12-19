# 163　闭集上的透视对应与内线相交

**Perspectivity and intersecting lines in a closed set**

Zijia Zhang · CLXIII · 2026-12-19

[中文](papers/Quadrangle_ZH.pdf) · [English](papers/Quadrangle_EN.pdf) · [Lean](QuadrangleMain.lean) · [Log](build-log.txt) · [ZIP](Quadrangle_Lean4.zip)

该对应是八个点与八条线之间的双射。因而闭集中任意两条不同内线恰交一点。证明只用原图的唯一公共邻点规则与封闭性。

The correspondence is a bijection between eight points and eight lines. Thus two distinct internal lines in a closed set meet exactly once. The argument uses closure and uniqueness of common neighbors in the original graph.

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
