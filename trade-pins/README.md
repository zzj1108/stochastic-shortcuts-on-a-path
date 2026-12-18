# 86　排除五步不立即折返的紧交换

**Excluding five tight exchanges without immediate reversal**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXXVI · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-pins/papers/Pins_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-pins/papers/Pins_EN.pdf) · [Lean](PinsMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/trade-pins/Pins_Lean4.zip) · [复算](checks/check.py)

假设存在 57 度摩尔图。在其 400 点独立集之间，不立即折返的紧交换至多连续进行四次。由此，紧交换森林每个分量的直径至多为四。

In a hypothetical degree-57 Moore graph, a walk of tight exchanges among independent 400-sets has at most four steps without immediate reversal. Each component of the tight exchange forest therefore has diameter at most four.

第 79 篇的五步上界改进为四步。第五步要求至少九个位置，容量却只有八。结论是条件性的，四步可达性未定。

Lean 4.19.0 · `Trade.Five.avoid`, `Trade.Five.capacity`, `Trade.noFive86`, `Trade.fourSteps86`.

## 复现 · Reproduction

从解压后的 trade-pins 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted trade-pins directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Pins_ZH.pdf
typst compile en.typ Pins_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
