# 140　441 取等与两条缺线的重建

**Equality at 441 and reconstruction of two missing lines**

Zijia Zhang · CXL · 2026-12-19

[中文](papers/Valency_ZH.pdf) · [English](papers/Valency_EN.pdf) · [Lean](ValencyMain.lean) · [Log](build-log.txt) · [ZIP](Valency_Lean4.zip)

恰有一个点在线上出现六次，十四个点出现七次，四十二个点出现八次。十四个七次点的共线图是完全二分图 K₇,₇。两侧分别加上唯一的六次点，得到两条各与每条旧线恰交一次的八点线。

Exactly one point has multiplicity six, fourteen have multiplicity seven and forty-two have multiplicity eight. The collinearity graph on the fourteen points is complete bipartite with parts of size seven. Adjoining the unique sixfold point to each part yields two eight-point lines meeting each old line once.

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
