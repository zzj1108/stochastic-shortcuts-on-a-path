# 156　奇数行和迫使 48 个共同删点邻集补全

**An odd row sum forces completion at size 48**

Zijia Zhang · CLVI · 2026-12-19

[中文](papers/Parity_ZH.pdf) · [English](papers/Parity_EN.pdf) · [Lean](ParityMain.lean) · [Log](build-log.txt) · [ZIP](Parity_Lean4.zip)

大小至少为 48 的族可保留全部原成员，在原图中补到 57。大小为 48 时，至少有一个标签的重数为七。此前二次矩单独使用时，在此处只能给出等号。

Any such family of size at least 48 embeds in a family of size 57 in the same graph. At size 48 a label of multiplicity seven must occur. The quadratic moment bound alone reaches equality here.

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
