# 154　饱和星心的删点平面与三点唯一性

**Deletion planes and triple uniqueness at a saturated hub**

Zijia Zhang · CLIV · 2026-12-19

[中文](papers/Projective_ZH.pdf) · [English](papers/Projective_EN.pdf) · [Lean](ProjectiveMain.lean) · [Log](build-log.txt) · [ZIP](Projective_Lean4.zip)

每点恰在 57 个平面上。通过该点的两条不同线，恰由一个紧邻集同时加入对应的两个外部点。任意不共线三点确定唯一删点平面。

Each point lies on 57 planes. For two distinct lines through it, exactly one tight neighbor adds both exterior labels. Each noncollinear triple determines a unique deletion plane.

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
