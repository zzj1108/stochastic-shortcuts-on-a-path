# 164　从两点封闭性重建唯一紧交换

**A unique tight exchange from pair closure**

Zijia Zhang · CLXIV · 2026-12-19

[中文](papers/Transversals_ZH.pdf) · [English](papers/Transversals_EN.pdf) · [Lean](TransversalsMain.lean) · [Log](build-log.txt) · [ZIP](Transversals_Lean4.zip)

这样的 P 恰为某个紧交换的删点集，且交换结果唯一。这里的充分性将仅涉及中心点线关系的封闭检验转化成原图上的构造。

Such a P is precisely the deletion set of a tight exchange, with unique result. Sufficiency turns a closure test involving only incidence at the center into a construction in the original graph.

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
