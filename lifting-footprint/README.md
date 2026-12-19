# 142　外部顶点的八类邻点定位

**Locating the eight classes met by an exterior vertex**

Zijia Zhang · CXLII · 2026-12-19

[中文](papers/Footprint_ZH.pdf) · [English](papers/Footprint_EN.pdf) · [Lean](FootprintMain.lean) · [Log](build-log.txt) · [ZIP](Footprint_Lean4.zip)

每个这样的 S 恰有八点。如果 z 不属于任何旧紧邻集，且 S 含有重数七的点 y，那么 S 就是 y 确定的候选缺线。

Each such S has eight points. If z is outside every old tight neighbor and S contains a point y of multiplicity seven, then S is precisely the candidate missing line at y.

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
