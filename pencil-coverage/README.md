# 136　投影失配与六个可用中心

**Projection mismatches and six usable centers**

Zijia Zhang · CXXXVI · 2026-12-19

[中文](papers/Coverage_ZH.pdf) · [English](papers/Coverage_EN.pdf) · [Lean](CoverageMain.lean) · [Log](build-log.txt) · [ZIP](Coverage_Lean4.zip)

给定 B 上异于 q 的点 r，总能取一条经过 r 的横线，使它在两条轴线之外的六个点全部给出保持配对的投影。

For any r on B distinct from q, some transversal through r has six points off the two axes, all giving projections that preserve the matchings.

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
