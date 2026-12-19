# 177　改动一个邻域即须更换全部邻域

**A change of neighborhood family replaces every row**

Zijia Zhang · CLXXVII · 2026-12-19

[中文](papers/Boundary_ZH.pdf) · [English](papers/Boundary_EN.pdf) · [Lean](BoundaryMain.lean) · [Log](build-log.txt) · [ZIP](Boundary_Lean4.zip)

要么 T 与 S 相等，要么两者完全无交。后一情形中，补全的 400 行自动给出原图 400 个不同紧邻集的编号。这里的相等允许中心位置重新编号。

Either T equals S or the families are disjoint. In the latter case the 400 rows automatically index 400 distinct tight neighbors in the original graph. Equality here allows reindexing center positions.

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
