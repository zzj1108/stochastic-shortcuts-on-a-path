# 79　不折返的紧交换至多五步

**At most five tight exchanges without immediate reversal**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXIX · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/sharpdegrees/papers/Sharp_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/sharpdegrees/papers/Sharp_EN.pdf) · [Lean](SharpMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/sharpdegrees/Sharp_Lean4.zip) · [复算](checks/check.py)

假设存在 57 度摩尔图。其 400 点独立集之间的紧交换，只要不立即折返，最多能连续进行五次。紧交换图的每个连通分量都是直径至多为五的树。

In a hypothetical degree-57 Moore graph, a walk of tight exchanges between independent 400-sets has at most five steps if it never immediately reverses. Each component of the tight exchange graph is a tree of diameter at most five.

五步内的单侧差集大小依次为 57、105、147、180、207。Lean 证明正长度不立即折返游走端点互异且长度至多五，森林和直径结论由此推出。

Lean 4.19.0 · `Trade.Reduced`, `Trade.profile79`, `Trade.forest79`. No component attaining the bound has been constructed.

## 复现 · Reproduction

从解压后的 sharpdegrees 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted sharpdegrees directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Sharp_ZH.pdf
typst compile en.typ Sharp_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
