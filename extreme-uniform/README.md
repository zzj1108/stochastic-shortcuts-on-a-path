# 153　紧交换度数的 342 与 400 间隙

**The gap between tight degrees 342 and 400**

Zijia Zhang · CLIII · 2026-12-19

[中文](papers/Uniform_ZH.pdf) · [English](papers/Uniform_EN.pdf) · [Lean](UniformMain.lean) · [Log](build-log.txt) · [ZIP](Uniform_Lean4.zip)

紧交换度数至多为 342 或恰好等于 400。后一种情形下每个外部点都恰好被加入八次。特别地，第 152 篇中的星心不能有 399 个邻集。

The tight degree is at most 342 or exactly 400. In the latter case every exterior point is added exactly eight times. In particular the hub of Paper 152 cannot have degree 399.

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
