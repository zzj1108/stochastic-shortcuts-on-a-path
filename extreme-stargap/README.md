# 152　大分量的星形刚性

**Star rigidity of large components**

Zijia Zhang · CLII · 2026-12-19

[中文](papers/StarGap_ZH.pdf) · [English](papers/StarGap_EN.pdf) · [Lean](StarGapMain.lean) · [Log](build-log.txt) · [ZIP](StarGap_Lean4.zip)

每个至少含 400 个成员的连通分量都是星形。存在一个成员与所有其他成员相邻，每个其他成员的唯一邻集就是它。

Every connected component of size at least 400 is a star. One member is adjacent to all the others, and each other member has this member as its unique neighbor.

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
