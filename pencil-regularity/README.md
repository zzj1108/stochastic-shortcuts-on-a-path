# 132　满基线上的例外点与对合

**Exceptional points and involutions on full lines**

Zijia Zhang · CXXXII · 2026-12-19

[中文](papers/Regularity_ZH.pdf) · [English](papers/Regularity_EN.pdf) · [Lean](RegularityMain.lean) · [Log](build-log.txt) · [ZIP](Regularity_Lean4.zip)

若满线至少有 33 条，则至多两条满线含有两个或更多只属于一条满线的点。其余满线上的每个分支都在八点上诱导无不动点对合。

With at least 33 full lines, at most two full lines contain two or more points belonging to just one full line. On every remaining full line each arm induces a fixed-point-free involution on its eight points.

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
