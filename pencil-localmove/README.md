# 134　单个方向见证下的局部投影

**Local projection from a single direction witness**

Zijia Zhang · CXXXIV · 2026-12-19

[中文](papers/LocalMove_ZH.pdf) · [English](papers/LocalMove_EN.pdf) · [Lean](LocalMoveMain.lean) · [Log](build-log.txt) · [ZIP](LocalMove_Lean4.zip)

对 B 上一点 p，若过 p 和 v 的线 E 有一个分支把 v 送到 p，则投影在 p 处传递这对分支。无需假设 E 是满线。

At a point p of B, the matched arms commute with projection if a single arm on the line E through p and v sends v to p. Fullness of E is unnecessary.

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
