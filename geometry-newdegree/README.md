# 179　反向点面替换精确恢复原图

**Exact recovery by reverse plane replacement**

Zijia Zhang · CLXXIX · 2026-12-19

[中文](papers/NewDegree_ZH.pdf) · [English](papers/NewDegree_EN.pdf) · [Lean](NewDegreeMain.lean) · [Log](build-log.txt) · [ZIP](NewDegree_Lean4.zip)

在 H 中存在一个紧邻集编号，使得按此编号作点面替换精确得到 G。因此任一次饱和替换都可以用合适的反向编号撤销。反向编号的选择是结论的一部分。

There exists an indexing of tight neighbors in H for which plane replacement returns exactly G. Every saturated replacement therefore admits a reverse indexing that undoes it. The existential choice of reverse indexing matters.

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
