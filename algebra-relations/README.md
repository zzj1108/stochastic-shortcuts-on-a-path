# 186　第三层的 42 条路径与外部交数

**Forty-two paths to the third layer and the intersection array**

Zijia Zhang · CLXXXVI · 2026-12-19

[中文](papers/Relations_ZH.pdf) · [English](papers/Relations_EN.pdf) · [Lean](RelationsMain.lean) · [Log](build-log.txt) · [ZIP](Relations_Lean4.zip)

每个剩余点有 42 条来自起点的三步路径，任一对外部点距离至多三。所得交数列与文献中已知的距离正则图参数一致。

Every residual vertex receives 42 length-three paths from the root. Exterior distances are at most three. The resulting intersection array agrees with the known distance-regular parameters.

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
