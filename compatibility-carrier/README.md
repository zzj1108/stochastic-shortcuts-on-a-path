# 111　两条基线的共同选点与连接线

**A shared selection on the join of two directions**

Zijia Zhang · Stochastic Shortcuts on a Path, CXI · 19 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/compatibility-carrier/papers/Carrier_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/compatibility-carrier/papers/Carrier_EN.pdf) · [Lean](CarrierMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/compatibility-carrier/Carrier_Lean4.zip) · [复算](checks/check.py)

不同基线的两个分支在一条由错排确定的直线上选中同一个外部顶点。该直线由两个逆像唯一确定。

Two arms on different bases select the same exterior vertex on a line determined by their derangements. Two inverse images specify the line.

Lean 4.19.0 · `Trade.Dir111.read`, `Trade.join111`.

## 复现 · Reproduction

从解压后的 compatibility-carrier 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted compatibility-carrier directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Carrier_ZH.pdf
typst compile en.typ Carrier_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
