# 158　双计数把共同删点补全门槛降至 46

**Double counting lowers the completion threshold to 46**

Zijia Zhang · CLVIII · 2026-12-19

[中文](papers/OddLines_ZH.pdf) · [English](papers/OddLines_EN.pdf) · [Lean](OddLinesMain.lean) · [Log](build-log.txt) · [ZIP](OddLines_Lean4.zip)

必有七重标签。任意至少有 46 个成员的共同删点族都能保留原成员补到 57。证明用到每一块的重数和，而非只看所有标签的总和。

A sevenfold label must occur. Every common-deletion family with at least 46 members extends to 57 while retaining all its members. The proof uses the multiplicity sum on each block.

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
