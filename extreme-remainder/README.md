# 157　大小为 47 时的整数余量障碍

**An integer obstruction at size 47**

Zijia Zhang · CLVII · 2026-12-19

[中文](papers/Remainder_ZH.pdf) · [English](papers/Remainder_EN.pdf) · [Lean](RemainderMain.lean) · [Log](build-log.txt) · [ZIP](Remainder_Lean4.zip)

必有七重标签，故每个大小至少为 47 的共同删点族均能扩张到 57。此处只需要矩恒等式、重数上限和整数性来迫使七重标签出现。

A sevenfold label must occur, so every common-deletion family of size at least 47 extends to 57. The forcing argument uses just the two moments, the multiplicity cap and integrality.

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
