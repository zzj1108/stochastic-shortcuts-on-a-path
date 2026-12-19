# 133　分支亏损与两个高重数点

**Arm deficits and two points of high multiplicity**

Zijia Zhang · CXXXIII · 2026-12-19

[中文](papers/Loss_ZH.pdf) · [English](papers/Loss_EN.pdf) · [Lean](LossMain.lean) · [Log](build-log.txt) · [ZIP](Loss_Lean4.zip)

若分支总数至少 351，则存在阈值 k 为五或六，使得至多九条线满足 a 加 k 不超过八。W 非空，且其中每条线至少有两个不同点各自属于至少 k 条 W 中的线。

For a total of at least 351 arms, one threshold k equal to five or six leaves at most nine lines with a plus k at most eight. The family W is nonempty and every member has two distinct points each on at least k members of W.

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
