# 168　饱和的封闭判据与失败次数间隙

**Closure characterizes saturation with a gap in failure counts**

Zijia Zhang · CLXVIII · 2026-12-19

[中文](papers/Certificates_ZH.pdf) · [English](papers/Certificates_EN.pdf) · [Lean](CertificatesMain.lean) · [Log](build-log.txt) · [ZIP](Certificates_Lean4.zip)

饱和等价于所有候选封闭。若有一次失败，则至少有 223440 次失败，占所有试验的五分之一。由第 160 篇，这也给出判别 401 星形中心的纯关联条件。

Saturation is equivalent to closure of every candidate. One failure implies at least 223440 failures, a fifth of all trials. By Paper 160 this gives an incidence criterion for the center of a star of size 401.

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
