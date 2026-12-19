# 174　原点邻域与加入集的分离

**Separating point neighborhoods from addition sets**

Zijia Zhang · CLXXIV · 2026-12-19

[中文](papers/DualTrades_ZH.pdf) · [English](papers/DualTrades_EN.pdf) · [Lean](DualTradesMain.lean) · [Log](build-log.txt) · [ZIP](DualTrades_Lean4.zip)

两类集合的交数只能为零或八，因此不会相等，也不会恰交一点。另有一个单射性结论，两个紧邻集的加入集若相同，紧邻集本身就相同。

The two types intersect in zero or eight positions. They cannot coincide or have intersection size one. Moreover equal addition sets of tight neighbors imply equal neighbors.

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
