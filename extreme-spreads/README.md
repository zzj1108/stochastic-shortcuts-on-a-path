# 155　由外部点的投影重建饱和星心

**Reconstructing a saturated hub from exterior projections**

Zijia Zhang · CLV · 2026-12-19

[中文](papers/Spreads_ZH.pdf) · [English](papers/Spreads_EN.pdf) · [Lean](SpreadsMain.lean) · [Log](build-log.txt) · [ZIP](Spreads_Lean4.zip)

C 有 400 个紧邻集，当且仅当对每个 x 和每对不同标签，都有包含这一对的八元组 P 满足下式。检验只用原图与 C。尚不知道有没有满足检验的实例。

C has 400 tight neighbors exactly when, for every x and every distinct pair of labels, some eight-set P containing that pair satisfies the test below. Only the original graph and C enter the test. Existence of a passing instance is open.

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
