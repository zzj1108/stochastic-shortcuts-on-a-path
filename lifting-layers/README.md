# 149　超过 401 个成员时的中心结构

**The center of a family larger than 401**

Zijia Zhang · CXLIX · 2026-12-19

[中文](papers/Layers_ZH.pdf) · [English](papers/Layers_EN.pdf) · [Lean](LayersMain.lean) · [Log](build-log.txt) · [ZIP](Layers_Lean4.zip)

如果 M 有超过 401 个成员，则 L 必须恰有 57 个成员，并且它们都删去了 C 中的同一点。

If M contains more than 401 members, the first layer must have exactly 57 members and all of them omit a common point of C.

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
