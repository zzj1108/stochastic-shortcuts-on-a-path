[返回总目录 · Home](../../README.md)　·　[581–600](../README.md)　·　[整合卷 XIII · Model](../../integrated/13/README.md)

# 固定五圈的着色与刚性 / Colourings at a fixed pentagon

Zijia Zhang · 2026 · Working papers with AI assistance · 未经同行评审

这里收录已完成独立复算的长篇工作稿。每篇都从同一组图论假设出发。是否存在满足这些假设的 57 度摩尔图，仍未由这些结果判定。每份复现包内附新旧模块清单、Lean 4.19.0 源码、检查日志与补充计算。在解压目录运行 `sh replay.sh` 和 `python check.py`。形式化的具体范围见各篇。

Only completed studies are listed. All graph implications are conditional. No existence claim is made. Each archive includes the dependencies and a manifest of new modules. Rebuild with Lean 4.19.0 using `sh replay.sh`, then verify supplementary computations with `python check.py`.

## [601　固定五圈的着色唯一性与二十点缺口](../../papers/601.md)

**Rigidity at a fixed pentagon and a gap of twenty**

固定同一个五圈，若两种合格着色分别有 M≥536 和 M′≥531 个单色远点，则二者均恰有 550 个，且存在唯一的颜色置换同时匹配边缘色类及单色块。无需限制两个单色点集的交集。

For two such colourings at the same pentagon, M≥536 and M′≥531 force both counts to equal 550. A unique permutation matches both rim classes and monochromatic blocks. There is no assumption on the intersection of the two unions.

[中文 PDF](../601/ZH.pdf) · [English PDF](../601/EN.pdf) · [Lean](../601/P601.lean) · [Log](../601/build.log) · [复现包 · Reproduce](../601/proof.zip)

