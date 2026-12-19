# 181　外部图的两步邻域与 448 个剩余点

**Two-step neighborhoods and 448 residual vertices**

Zijia Zhang · CLXXXI · 2026-12-19

[中文](papers/Shell_ZH.pdf) · [English](papers/Shell_EN.pdf) · [Lean](ShellMain.lean) · [Log](build-log.txt) · [ZIP](Shell_Lean4.zip)

每个顶点的外部度数为 49，到它外部距离恰为二的点有 2352 个。去掉起点及这两层后恰剩 448 点。这里尚未假定外部图连通或 C 饱和。

Each vertex has exterior degree 49 and exactly 2352 vertices at exterior distance two. Removing the root and both layers leaves 448 vertices. No connectivity or saturation assumption is made.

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
