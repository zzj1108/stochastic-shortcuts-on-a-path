# 173　点面替换保持 57 度摩尔图条件

**Plane replacement preserves the degree-57 Moore property**

Zijia Zhang · CLXXIII · 2026-12-19

[中文](papers/DualMoore_ZH.pdf) · [English](papers/DualMoore_EN.pdf) · [Lean](DualMooreMain.lean) · [Log](build-log.txt) · [ZIP](DualMoore_Lean4.zip)

任意平面编号均产生同阶同度的摩尔图。这个条件构造没有断言所得图与原图非同构，也没有提供原图的存在性证明。

Every plane indexing yields a Moore graph of the same order and degree. This conditional construction neither asserts nonisomorphism to the original nor proves existence of an initial graph.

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
