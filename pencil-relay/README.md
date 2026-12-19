# 135　借助第三条基线传递分支

**Relaying an arm through a third line**

Zijia Zhang · CXXXV · 2026-12-19

[中文](papers/Relay_ZH.pdf) · [English](papers/Relay_EN.pdf) · [Lean](RelayMain.lean) · [Log](build-log.txt) · [ZIP](Relay_Lean4.zip)

若 E 上的分支数与 k 之和大于八，则投影仍在 p 处传递分支。这个条件只使用数量，不要求预先知道可用的方向。

If the arm count on E plus k exceeds eight, projection still transports the matched arms at p. Only the count is needed, without specifying an available direction.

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
