# 148　四十九至五十六条基线的补全定理

**Completion for families of 49 through 56 lines**

Zijia Zhang · CXLVIII · 2026-12-19

[中文](papers/Interval_ZH.pdf) · [English](papers/Interval_EN.pdf) · [Lean](IntervalMain.lean) · [Log](build-log.txt) · [ZIP](Interval_Lean4.zip)

若 d 介于 49 与 56 之间，则可保留全部已有成员并扩充到 57 个。特别地，若 L 包含 C 的全部紧邻集且共同删去 x，则其大小至多为 48 或恰等于 57。

Every family of size 49 through 56 extends to size 57 while retaining its original members. In particular a full neighborhood with a common deletion has size at most 48 or exactly 57.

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
