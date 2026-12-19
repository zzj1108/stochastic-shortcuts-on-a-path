# 145　四十九行的唯一交点与独立性

**Unique intersections and independence of 49 rows**

Zijia Zhang · CXLV · 2026-12-19

[中文](papers/Pairing_ZH.pdf) · [English](papers/Pairing_EN.pdf) · [Lean](PairingMain.lean) · [Log](build-log.txt) · [ZIP](Pairing_Lean4.zip)

任意两行在 C 中恰有一个公共邻点。特别地，Q 自身是原图中的独立集。这给出了将局部缺线提升到原图时所需的内部无边性。

Any two different rows have exactly one common neighbor in C. In particular Q is independent in the original graph. This supplies the internal independence needed for lifting a missing trace.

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
