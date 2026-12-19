# 167　固定一点的封闭候选计数

**Counting closed candidates at a fixed point**

Zijia Zhang · CLXVII · 2026-12-19

[中文](papers/Veblen_ZH.pdf) · [English](papers/Veblen_EN.pdf) · [Lean](VeblenMain.lean) · [Log](build-log.txt) · [ZIP](Veblen_Lean4.zip)

2793 次试验中，恰有 49k 次给出封闭候选。因此这一点的全部试验通过当且仅当 k 为 57。未通过次数必为 49 的倍数。

Exactly 49k of the 2793 trials give closed candidates. Thus all trials at this point pass exactly when k is 57. The failure count is a multiple of 49.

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
