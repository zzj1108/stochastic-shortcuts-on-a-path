# 166　单个候选平面的 49 重投影判据

**A fiber test for one candidate plane**

Zijia Zhang · CLXVI · 2026-12-19

[中文](papers/Reconstruction_ZH.pdf) · [English](papers/Reconstruction_EN.pdf) · [Lean](ReconstructionMain.lean) · [Log](build-log.txt) · [ZIP](Reconstruction_Lean4.zip)

下列条件等价。F 封闭。存在删去 x 并加入 Y 的标签的紧邻集。该投影组恰有 49 条线。判据对单个候选成立，毋须预设所有平面同时存在。

Three conditions are equivalent. F is closed. A tight neighbor deletes x and adds the label of Y. The projection group has size 49. This applies to one candidate without presupposing simultaneous existence of all planes.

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
