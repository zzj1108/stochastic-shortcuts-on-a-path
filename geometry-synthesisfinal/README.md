# 180　401 取等与固定外部图的补全唯一性

**Equality at 401 and uniqueness of exterior completion**

Zijia Zhang · CLXXX · 2026-12-19

[中文](papers/SynthesisFinal_ZH.pdf) · [English](papers/SynthesisFinal_EN.pdf) · [Lean](SynthesisFinalMain.lean) · [Log](build-log.txt) · [ZIP](SynthesisFinal_Lean4.zip)

所有紧交换分量均至多有 399 个成员，当且仅当每个 C 的补全在只允许中心重编号的意义下唯一。存在 401 分量恰等价于某个 C 有第二种补全。两种可能尚未判定。

All tight exchange components have at most 399 members exactly when every C has a unique completion up to reindexing the center alone. A component of size 401 exists exactly when some C admits a second completion. Which alternative holds remains open.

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
