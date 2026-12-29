# Study 851 · 彼得森副本与修正表的联合下界

Zijia Zhang · 2026-12-30 · AI 辅助研究稿，未经同行评审 · AI-assisted working paper, not peer reviewed

[中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean 4](P851.lean) · [构建记录](build.log) · [复算记录](check.log) · [逐页像素摘要](visual.log)

假设宿主及前作的运输、矩阵关系成立，30P+d 至少为 1352+L。第 7–8 节为共同覆盖引理。结论仍允许 P 为零。第 11 节列出形式化边界。

Under the host and earlier transport and matrix assumptions, 30P+d reaches 1352+L. The common cover lemma is in Sections 7–8. Zero copies remain possible. Section 11 details the limits of verification.

## 核验 · Verification

在本目录或解压后的目录中执行下列命令。需要 Lean 4.19.0、Python 3.12 和常用 POSIX 工具及 sha256sum。首次校验只需 Lean 标准库和 Python 标准库。

Run in this directory or in the extracted archive with Lean 4.19.0, Python 3.12, POSIX utilities and sha256sum. Only the Lean and Python standard libraries are used for the mathematical checks.

```sh
sh replay.sh
```

1. The checksum list covers both manuscripts, both PDFs, proof source, scripts, this guide and logs. The external archive digest is recorded separately in the repository.
2. A fresh directory receives only the proof source and independent checker. The script compares all 32 theorem dependency reports and the output from direct enumeration to the supplied logs.
3. For PDF reproduction use `PAGES=1 sh replay.sh`. The reference environment uses PyMuPDF 1.26.6, fonttools 4.61.1, and DejaVu Sans regular, bold and mono fonts from Debian. Set DEJAVU to their directory if necessary. Page comparison uses SHA-256 of the raw RGB samples at 144 dpi. Different font or rendering versions can change these values.

## 形式化边界 · Formal scope

程序从正文所证的数值及矩阵输入出发。SimpleGraph、运输表示的构造、谱界以及从实际图到 Exterior 和 SmallData 的转换仍需人工审查。小图试验只用于核对方向读回等恒等式。

The proofs start from explicit data in the paper. The graph model, transport construction, spectral argument and construction of Exterior and SmallData from an actual graph still require human review. The small graphs test identities and supply no degree-57 instance.

| Lean | Paper inputs |
| --- | --- |
| inverse, grid, bootstrap, masterCap | §§3–5, row estimates, replication and spectral mixing |
| lightH, lightD, commonSize | §6, endpoint injections and incidence sums |
| supportGap, line, single | §7, support counts from host geometry |
| exteriorCover, compression | §8, available columns and evaluated block identities |
| privatePrice, manyRows, noSmall | §9, recovery from a common cover |
| ledger, main | §§1–2, 10, earlier counts and SmallData |
