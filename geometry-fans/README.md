# 165　线与线外一点张成的唯一候选平面

**The only candidate plane spanned by a line and an external point**

Zijia Zhang · CLXV · 2026-12-19

[中文](papers/Fans_ZH.pdf) · [English](papers/Fans_EN.pdf) · [Lean](FansMain.lean) · [Log](build-log.txt) · [ZIP](Fans_Lean4.zip)

F 恰有 57 点并包含 Y。任何同时包含 x 和 Y 的封闭 57 点集都等于 F。这个候选集无条件存在，但它自身是否封闭尚须检验。

F has exactly 57 points and contains Y. Any closed 57-set containing both x and Y equals F. The candidate always exists, although its closure requires a separate check.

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
