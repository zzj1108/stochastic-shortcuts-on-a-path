# 38　任意条独立随机捷径的预算集中定理

**Budget concentration for any finite number of independent shortcuts**

Zijia Zhang · Stochastic Shortcuts on a Path, XXXVIII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/concentration/papers/Concentration_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/concentration/papers/Concentration_EN.pdf) · [Lean](ConcentrationMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/concentration/Concentration_Lean4.zip) · [复算](checks/check.py)

任意有限条独立、免费、双向捷径，固定开通概率之和 $s\le1$。令 $Q=\sum_{i<j}p_i p_j$。每种布局的平均距离都至少为

$$
(1-(\sqrt{2}-1)s)/3+Q/45.
$$

零预算时所有概率都为零。正预算时，最优分配恰好把预算交给一条捷径。该捷径位于路径中心，长度为 $2-\sqrt{2}$，其余零概率边不影响结果。系数与边数无关。

For every finite number of independent shortcuts on a unit path, the allocation minimum at total rate at most one is attained by concentrating on one label. The proof controls the excess number of simultaneous openings by the second elementary symmetric sum. No fixed upper bound on the number of edges is required.

Lean 4.19.0 · `Many38.collisions` · `Many38.by_count` · `Many38.concentration` · `Many38.attainment`

## 复现 · Reproduction

从解压后的 concentration 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted concentration directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Concentration_ZH.pdf
typst compile en.typ Concentration_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
