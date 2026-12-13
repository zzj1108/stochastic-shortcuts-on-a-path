# 路径图上两条独立随机捷径的首个最优布局转变

**Zijia Zhang** · [中英文论文](Two_Shortcuts_Zijia_Zhang_alphaXiv.pdf) · [形式化证明入口](lean/Paper.lean) · [复现方法](README.md)

这是论文主要定理的中文网页证明，按推理顺序列出相应的 Lean 源文件。顶点从 0 开始编号。

## 1　从随机开通到直线交点

路径有 $n$ 个顶点 $0,\ldots,n-1$，原有边始终可用。布局 $X$ 由两条不同的捷径 $e,f$ 组成。每条捷径连接两个不相邻的顶点，允许两条捷径共享端点。所有边无向且长度为一。两条捷径独立地以概率 $p$ 开通，开通状态确定后才选择最短路。

记 $W(G)$ 为所有无序顶点对的最短距离之和，$g(e)=W(P_n)-W(P_n+e)$。令

$$
S=g(e)+g(f), \qquad T=W(P_n)-W(P_n+e+f).
$$

把四种开通状态分别求和，得到期望节省量 $p(1-p)S+p^2T$。当 $p>0$ 时，除以 $p$ 得到直线 $(1-p)S+pT$。取所有可行布局中字典序最大的二元组 $(S_0,T_0)$。布局有限，所以这条直线在充分小的正概率下最优。对应同一二元组的布局始终并列。

对每个竞争布局，记 $L=S_0-S$、$H=T-T_0$。相对初始直线的增量为 $pH-(1-p)L$。只有 $L,H$ 同时为正时才会在开区间内从下方穿过初始直线，故

$$
p_n=\min_{X:\, L(X)>0,\ H(X)>0}\frac{L(X)}{L(X)+H(X)}.
$$

空集表示没有内部转变。下文证明充分大的 $n$ 一定有转变。

**主要结论**　存在绝对常数 $c,C>0$，对所有充分大的 $n$ 有

$$
\frac{c}{n^2}\le p_n\le\frac{C}{n}.
$$

这两个量级都在无限子序列上达到，因而不存在实数 $\alpha$ 使整个序列满足 $p_n=\Theta(n^{-\alpha})$。

## 2　单条捷径的收益与稳定性

对应源码包括 [GainFormula.lean](lean/GainFormula.lean)、[EndpointSquare.lean](lean/EndpointSquare.lean) 和 [OptimumPosition.lean](lean/OptimumPosition.lean)。

对 $e=(a,b)$ 记 $k=b-a$、$\ell=a$、$r=n-1-b$、$t=\ell+r$。在区间 $[a,b]$ 外的两点若位于同侧则节省为零，若分处两侧则节省 $k-1$。一内一外时，每个外点的总贡献为

$$
\sum_{j=0}^k(2j-k-1)_+=\lfloor k^2/4\rfloor,\qquad x_+=\max(x,0).
$$

两点均在区间内且相距 $j$ 时有 $k+1-j$ 对这样的点。将正项分别按奇偶求和，得到

$$
\begin{aligned}
g(e)&=(k-1)\ell r+t\lfloor k^2/4\rfloor+V(k),\\
V(k)&=\sum_{j=0}^k(k+1-j)(2j-k-1)_+,\\
V(2m)&=\frac{m(m+1)(2m+1)}{6},\\
V(2m+1)&=\frac{m(m+1)(m+2)}{3}.
\end{aligned}
$$

固定跨度时，只有 $\ell r$ 随位置而变，最大值必在 $|\ell-r|\le1$ 处取得。

设 $q=(a_0,b_0)$ 是任一最优单边，$M=g(q)$，$\rho(e)=\max(|a-a_0|,|b-b_0|)$。令 $d=(\ell-r)/2$，把 $t=n-1-k$ 代入上式。由于取整误差至多为一且 $V(k)=(k^3+3k^2)/24+O(k)$，一致地有

$$
g(e)=F(k)-(k-1)d^2+O(n),\qquad
F(k)=\frac{(k-1)t^2}{4}+\frac{tk^2}{4}+\frac{k^3+3k^2}{24}.
$$

在 $[2,n-1]$ 上，$-F''(k)=(2n-k-1)/4$ 介于 $n/4$ 和 $n/2$ 之间。归一化多项式 $F(ns)/n^3$ 在 $[0,1]$ 上一致收敛到 $s(1-s)/4+s^3/24$。后者求导后可见唯一最大点为 $2-\sqrt2$，故连续最大点 $\kappa$ 满足 $\kappa/n\to 2-\sqrt2$，最终在区间内部。

将 $\kappa$ 舍入到最近的整数跨度并居中。由曲率上界，舍入损失为 $O(n)$，故 $M\ge F(\kappa)-O(n)$。再用曲率下界得

$$
M-g(e)\ge \frac n8(k-\kappa)^2+(k-1)d^2-O(n).
$$

令 $e=q$ 可知最优跨度为 $\kappa+O(1)$。当 $k\ge n/4$ 时，两端点为 $(n-1\mp k)/2+d$，上式两个平方项控制端点偏移。当 $k<n/4$ 时，第一项本身已为 $\Omega(n^3)$，且 $\rho(e)\le n$。因此对某些绝对常数有

$$
M-g(e)\ge cn\rho(e)^2-Cn,\qquad
\frac{b_0-a_0}{n}\to2-\sqrt2,\qquad
\frac{a_0}{n}\to\frac{\sqrt2-1}{2}.
$$


## 3　一致下界、上界与存在性

对应源码包括 [UniformBound.lean](lean/UniformBound.lean) 和 [UniformRates.lean](lean/UniformRates.lean)。

对布局 $X=\{e,f\}$ 令 $R=\max(\rho(e),\rho(f))$。将两条捷径都移到 $q$ 的位置。一条简单最短路对每条捷径至多使用一次，每端偏移可沿原路径补回至多 $R$ 步，故每对顶点的距离至多增加 $4R$。反过来，用 $e$ 模拟 $q$ 也得到相同上界。因此

$$
|T-M|\le4R\binom n2.
$$

取 $q$ 并把它的一个副本平移一格。由端点极限，对充分大的 $n$ 此布局可行。由单边公式及居中性，平移损失至多 $2n$。因此 $S_0\ge2M-2n$。对偏移较远的边应用第 2 节的不等式，得到 $L\ge cnR^2-Cn$。初始布局满足 $L=0$，故其 $R=O(1)$，从而 $|T_0-M|\le C_0n^2$。调节常数后，每个竞争布局都满足

$$
L\ge cnR^2-Cn,\qquad H\le Cn^2(R+1).
$$

### 下界

选取充分大的固定常数 $R_0$。当 $R>R_0$ 时，$L\ge cnR^2/2$，故 $H/L=O(n/R)$。当 $R\le R_0$ 时，参与首次交点竞争的正整数 $L$ 至少为 1，故 $H/L=O(n^2)$。将其代入 $1/(1+H/L)$ 即得 $c/n^2$ 下界。

还有一个更强的结论。对任意固定 $\eta>0$，若 $L\ge\eta n$，则在上述两种情况下均有 $H/L=O_\eta(n)$，故此类布局的交点不早于 $c_\eta/n$。

### 存在一个给出上界的竞争布局

保留 $q=(a,b)$，再放置左移 $h$ 格的 $(a-h,b-h)$，其中 $h$ 是稍后选定的正整数。记 $k=b-a$。考虑满足

$$
0\le x\le a-h,\qquad a+2k/3\le y\le a+3k/4
$$

的顶点对。对充分大的 $n$，有 $y\le b-h$，使用 $q$ 比直走短。改用左移的边，进入捷径前和离开捷径后各缩短 $h$ 步。其余点对仍可使用 $q$。由端点极限，存在与固定的 $h$ 无关的 $\gamma>0$，使充分大的 $n$ 至少有 $\gamma n^2$ 对这样的点。故 $T\ge M+2\gamma hn^2$。

选 $h$ 使 $2\gamma h>C_0+1$，于是 $H\ge n^2$。按单边公式，平移损失为 $(k-1)[h^2-h(\ell-r)]$，所以 $L\le 2M-S\le n(h^2+h)$。因 $H>0$，字典序最大性强制 $L>0$。这给出一个内部交点，且其值至多为 $C/n$，完成一致界的证明。

## 4　最优跨度与两条佩尔子序列

对应源码包括 [SpanRanks.lean](lean/SpanRanks.lean)、[OrbitBounds.lean](lean/OrbitBounds.lean) 和 [OrbitLimits.lean](lean/OrbitLimits.lean)。

令 $n=2(\ell+m+1)$，其中 $\ell\ge0$、$m\ge1$。取 $a=\ell$、$b=\ell+2m+1$，定义

$$
q=(a,b),\qquad u=(a,b-1),\qquad v=(a+1,b).
$$

关于路径中点的反射固定 $q$，交换 $u,v$。对固定的 $n$，分别记跨度 $2j+1,2j$ 的最优收益为 $A_j,B_j$，置 $\ell_j=n/2-j-1$。奇跨度的最优两端余长为 $\ell_j,\ell_j$，偶跨度为 $\ell_j,\ell_j+1$，或其交换。代入单边收益公式，凡所涉及的跨度合法时都有

$$
\begin{aligned}
d_j&=A_j-B_j=\ell_j(\ell_j+1)-j(j-1)/2,\\
A_j-B_{j+1}&=j-d_j,\\
d_{j+1}-d_j&=-2\ell_j-j,\\
A_{j+1}-A_j&=2d_j-(n-2),\\
B_{j+1}-B_j&=2d_j-j.
\end{aligned}
$$

考虑满足 $d_m\in\{0,1\}$ 且 $\ell,m$ 均为 $\Theta(n)$ 的子序列。两类相邻增量都严格递减。在 $j=m$ 处，两者均为负，绝对值为 $\Omega(n)$。由 $d_{m-1}=d_m+2\ell+m+1$，在 $j=m-1$ 处两者均为正且为 $\Omega(n)$。因此两类最大值分别在 $2m+1$ 与 $2m$ 取得，同类其余跨度至少损失常数倍的 $n$。

即使跨度最优，奇跨度位置偏离中心一格也会让两端余长的乘积少 1。偶跨度偏离两个居中位置时该乘积至少少 2。由于乘积的系数为 $k-1=\Theta(n)$，故三条边 $q,u,v$ 之外的每条边，单边收益都比全局最优值至少小 $\eta n$，其中 $\eta>0$ 固定。

令 $z=2m-1$、$w=2\ell+1$，则 $n=z+w+2$ 且 $z^2-2w^2=-1-8d_m$。递推

$$
(z,w)\longmapsto(3z+4w,2z+3w)
$$

保持二次型及奇偶性，并使正坐标严格增加。从 $(7,5)$ 出发得到 $d_m=0$ 和 $n=14,72,410,\ldots$。从 $(21,15)$ 出发得到 $d_m=1$ 和 $n=38,212,1226,\ldots$。二次型恒定且 $w\to\infty$，故 $z/w\to\sqrt2$。由此

$$
\frac{\ell}{n}\to\frac{\sqrt2-1}{2},\qquad \frac m n\to1-\frac1{\sqrt2},
$$

验证了两者均为 $\Theta(n)$ 的条件。


## 5　联合收益差与精确极限

对应源码包括 [JointGain.lean](lean/JointGain.lean)、[SlowThreshold.lean](lean/SlowThreshold.lean)、[FastThreshold.lean](lean/FastThreshold.lean)、[FastLimit.lean](lean/FastLimit.lean) 和 [NoPower.lean](lean/NoPower.lean)。

### 两个布局的精确差值

写 $T(e,f)$ 表示联合收益。证明

$$
J=T(u,v)-T(q,u)=(\ell+1)(m-\ell-1).
$$

任意两条所讨论的捷径，其左端点相距至多一步，右端点也相距至多一步。若一条简单最短路先后反向使用这两条捷径，则从第一次进入到第二次离开的那段可用至多一步原路径代替。若两次方向相同，走完第一条后再沿原路径走至多一步就能到达第二条的出口。因此总能选取至多用一条捷径的最短路。对 $x<y$，反向使用一条捷径不会优于直走。

记 $C=|x-a|+1+|y-b|$。把 $q$ 换为 $u$，若 $y<b$ 则长度减一，否则加一。把 $q$ 换为 $v$，若 $x>a$ 则长度减一，否则加一。分别将两种布局的捷径路线与直走取最小。

- 若 $y<b$，两布局均可使用 $u$，距离相同。
- 若 $y\ge b$ 且 $x\le a$，原布局使用 $q$，布局 $\{u,v\}$ 多走一步。共有 $(\ell+1)^2$ 对。
- 若 $y\ge b$ 且 $x>a$，布局 $\{u,v\}$ 恰在 $C\le y-x$ 时节省一步。该条件等价于 $a+1\le x\le a+m$，共有 $m(\ell+1)$ 对。

节省的总步数减去多走的总步数就是 $J$。

### 两种衰减量级

第一条子序列满足 $d_m=0$。三条边 $q,u,v$ 均为最优单边，任意两条均给出 $S_0$。所有 $S<S_0$ 的布局都必须使用三条边以外的边，故 $L\ge\eta n$。由第 3 节的加强下界与一致上界，$p_n=\Theta(1/n)$。

第二条子序列满足 $d_m=1$。此时 $q$ 唯一最优，$u,v$ 各少一个单位。初始布局为 $\{q,u\}$ 及其镜像 $\{q,v\}$。布局 $\{u,v\}$ 有 $L=1$、$H=J=\Theta(n^2)$。任何使用三条边以外的边的竞争布局均满足 $L\ge\eta n-1$，其交点至少为常数倍的 $1/n$。故对这条子序列上充分大的 $n$，最先追平的必为 $\{u,v\}$，于是

$$
p_n=\frac{1}{1+(\ell+1)(m-\ell-1)}=\Theta(1/n^2).
$$

代入第 4 节的两个极限，得到

$$
n^2p_n\to
\left[\frac{\sqrt2-1}{2}\left(1-\frac1{\sqrt2}-\frac{\sqrt2-1}{2}\right)\right]^{-1}
=28+20\sqrt2.
$$

若整个序列满足 $p_n=\Theta(n^{-\alpha})$，第一条无限子序列强制 $\alpha=1$，第二条强制 $\alpha=2$，矛盾。证毕。

## 6　有限算例的全局最优性

对应源码包括 [MainExamples.lean](lean/MainExamples.lean)、[LargeExamples.lean](lean/LargeExamples.lean) 和 [Appendix/Index.lean](lean/Appendix/Index.lean)。

| 顶点数 $n$ | 单边损失 $L$ | 联合收益增量 $H$ | 首个临界值 |
| ---: | ---: | ---: | ---: |
| 7 | 3 | 1 | 3/4 |
| 8 | 1 | 1 | 1/2 |
| 14 | 4 | 5 | 4/9 |
| 38 | 1 | 24 | 1/25 |
| 212 | 1 | 792 | 1/793 |
| 1226 | 1 | 26670 | 1/26671 |

若 $D$ 是已有一条捷径时的距离矩阵，则加入 $(i,j)$ 后的距离为

$$
\min\{D(x,y),D(x,i)+1+D(j,y),D(x,j)+1+D(i,y)\}.
$$

这是因为简单最短路至多使用一次新边。对每个布局计算 $S,T$，再按第 1 节用整数交叉相乘比较交点，就能给出有限证书。对 $n=4,5,6$ 没有内部转变。[数据表](numerics/thresholds.csv)覆盖 $4\le n\le60$，其中端点编号从 1 开始。

对 $n=212,1226$，取 $(\ell,m)=(43,62),(253,359)$。令 $B=\binom n2$、$\Delta_e=M-g(e)$、$D_e=|a_e-a|+|b_e-b|$。枚举三条边之外的所有合法单边，考察

$$
J(\Delta_e-1)-B(D_e+1).
$$

两次最小值分别为 $2788$ 和 $8019340$，在 $(42,168)$ 和 $(252,972)$ 处分别取得。可运行 [crosscheck.py](numerics/crosscheck.py) 复算。正余量为何足以排除所有其余布局，理由如下。

若只用一条外部边 $e$，则 $L\ge\Delta_e-1$。初始布局含 $q$，故 $T_0\ge M$。把两条捷径都移到 $q$，另一条边的端点总位移至多为一，故 $H\le B(D_e+1)$。于是 $JL>H$。若两条都是外部边，则 $L=\Delta_e+\Delta_f-1$ 且 $H\le B(D_e+D_f)$。两份单边不等式相加再次给出 $JL>H$。对 $L,H>0$，这等价于 $L/(L+H)>1/(1+J)$，故其余布局不可能更早追平。

---

本文档根据双语论文整理。作者与 AI 辅助说明见[论文](Two_Shortcuts_Zijia_Zhang_alphaXiv.pdf)及[仓库首页](README.md)。
