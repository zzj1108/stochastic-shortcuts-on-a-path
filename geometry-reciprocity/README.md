# 175　固定外部图时单个邻域的分类

**Classifying a single row over a fixed exterior graph**

Zijia Zhang · CLXXV · 2026-12-19

[中文](papers/Reciprocity_ZH.pdf) · [English](papers/Reciprocity_EN.pdf) · [Lean](ReciprocityMain.lean) · [Log](build-log.txt) · [ZIP](Reciprocity_Lean4.zip)

每一行必为 G 的某个原点邻域，或为 G 中某个紧邻集的加入集。这个分类无须假设 C 已饱和，也不要求位置保持原编号。

Each row is an original point neighborhood in G or the addition set of a tight neighbor in G. Neither saturation nor preservation of the original indexing is assumed.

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
