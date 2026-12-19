# 143　由两类点生成四十九个外部顶点

**Generating 49 exterior vertices from two classes**

Zijia Zhang · CXLIII · 2026-12-19

[中文](papers/Weaving_ZH.pdf) · [English](papers/Weaving_EN.pdf) · [Lean](WeavingMain.lean) · [Log](build-log.txt) · [ZIP](Weaving_Lean4.zip)

分别从 y 类和 j 类各选一点，它们的唯一公共邻点给出一个双射。定义域是两类的笛卡尔积，值域是命中 P 的全部外部顶点，故恰有 49 个。

Choosing one point from each of the y and j classes and taking their unique common neighbor gives a bijection from the product of the two classes onto all exterior vertices with label set P. There are exactly 49.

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
