# 178　第二种邻域族的唯一性与存在判据

**Uniqueness and existence of a second neighborhood family**

Zijia Zhang · CLXXVIII · 2026-12-19

[中文](papers/LowerGap_ZH.pdf) · [English](papers/LowerGap_EN.pdf) · [Lean](LowerGapMain.lean) · [Log](build-log.txt) · [ZIP](LowerGap_Lean4.zip)

第二种邻域族若存在，必恰为全部紧交换加入集组成的族，因而唯一。它存在当且仅当 C 的紧交换度数为 400。这里不把外部顶点重新编号。

A second family, if present, consists of exactly all addition sets of tight exchanges and is unique. It exists exactly when C has tight degree 400. Exterior vertices are kept labeled.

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
