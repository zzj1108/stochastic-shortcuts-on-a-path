#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([三条随机捷径的公共交叠区间与双捷径精确下界],[A common interval for three stochastic shortcuts and a sharp two-shortcut bound])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第十七篇],[STOCHASTIC SHORTCUTS ON A PATH  /  XVII])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.16]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(15.0pt,15.2pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(20.5pt,17.8pt),justify:true,spacing:0.81em)
  show math.equation.where(block:true): set block(above:1.05em,below:1.05em)
  let sec(t)=block(above:18pt,below:12pt,text(font:sans,weight:"bold",size:14pt,fill:teal,t))
  let top(t)=block(above:0pt,below:13pt,text(font:sans,weight:"bold",size:18.8pt,fill:navy,hyphenate:false,t))
  let tag(t)=text(font:sans,weight:"bold",fill:teal,t)
  let boxnote(t)=block(width:100%,inset:(x:11pt,y:8pt),fill:rgb("#eef7f6"),stroke:(left:2.3pt+teal),t)
  let small(t)=block(text(size:b(11.1pt,11.3pt),fill:muted,t))
  let tab(cols,..args)=block(width:100%,
    text(size:b(12.2pt,12.2pt),table(columns:cols,align:center+horizon,inset:6.5pt,stroke:none,
    fill:(x,y)=>if y==0 {rgb("#d9eae9")} else if calc.odd(y) {rgb("#f2f6f8")} else {white},..args)))
  [
    #top(title)
    #text(font:sans,size:12pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,size:10pt,fill:muted)[#b([组合优化 · 连续网络 · Lean 4],[Optimization · Continuous networks · Lean 4])]
    #sec(b([摘要],[Abstract]))
    #b([在单位区间上添加三条免费双向捷径。每条捷径以概率 $p$ 独立开通。以两个独立均匀点之间的期望最短距离为目标，三条最优捷径在原路径上必须覆盖同一段吗？],[Add three free bidirectional shortcuts to the unit interval, each open independently with probability $p$. To minimize the expected shortest distance between independent uniform points, must the three spans cover a common interval?])
    #image("overlap.svg",width:100%)
    #small[#b([图 1　每行表示一条捷径在原路径上覆盖的区间。阴影从最靠右的左端点 $L$ 延伸到最靠左的右端点 $R$。图中三条弦无须共用端点。],[Figure 1. Each row shows the span of one chord along the original path. Shading runs from the rightmost left endpoint $L$ to the leftmost right endpoint $R$. No endpoints have to coincide.])]
    #v(7pt)
    #boxnote[#b([当 $0<p≤2/5$ 时，每个全局最优布局都满足 $R-L>0.007$。在 $0<p≤1/4$ 时，公共区间的长度严格超过 $0.19$，且公共区间包含 $[0.499,0.501]$。],[For $0<p≤2/5$, every global minimizer satisfies $R-L>0.007$. For $0<p≤1/4$ the length exceeds $0.19$ and the common interval contains $[0.499,0.501]$.])]
    #v(7pt)
    #b([证明用到一项独立结果。任意两条捷径同时开通时，平均距离的精确最小值为 $21/25-14 sqrt(14)/75$。由此可把三条弦的 15 种端点配对缩减到 6 种。我们也给出有限路径的显式界。],[The proof uses a sharp auxiliary result. With two shortcuts always open, the least mean distance is $21/25-14 sqrt(14)/75$. For three chords we reduce the 15 endpoint pairings to six and derive explicit bounds for finite paths.])
    #small[#b([尚未确定三条捷径的全局最优坐标及所需站点数。],[The globally optimal coordinates and number of sites for three shortcuts remain undetermined.])]

    #pagebreak()
    #top(b([1　模型与全局限制],[1　Model and global restriction]))
    #b([设 $v=((a_i,b_i))_(i=1)^3$，其中 $0≤a_i≤b_i≤1$。沿路径行走的费用等于距离。捷径开通时只能从一端免费到达另一端，不能从中间进入。对开通集合 $A$，令 $D_A$ 为网络距离对单位正方形的积分。],[Write $v=((a_i,b_i))_(i=1)^3$ with $0≤a_i≤b_i≤1$. Walking costs distance. An open chord permits free travel between its two ends, with no access along its interior. For open set $A$, let $D_A$ be the integral of the network distance over the unit square.])
    $ S=sum_(|A|=1) D_A, quad T=sum_(|A|=2) D_A, quad U=D_({1,2,3}). $
    $ E_p (v)=(1-p)^3/3+p(1-p)^2 S+p^2 (1-p) T+p^3 U. $
    #b([写 $L=max_i a_i$、$R=min_i b_i$。当 $R<L$ 时，差 $R-L$ 为负。比较对象取第十五篇的显式布局 $v_0=((a,c),(a,d),(b,d))$，其中],[Put $L=max_i a_i$ and $R=min_i b_i$. We retain the signed difference $R-L$, even when negative. Compare with the explicit trial $v_0=((a,c),(a,d),(b,d))$ of Paper XV, where])
    $ (a,b,c,d)=10^(-6)(174771,281289,681191,832689). $
    #sec(b([定理 1　公共区间],[Theorem 1. A common interval]))
    #b([若 $0<p≤2/5$ 且满足下式，则 $R-L>0.007$。],[If $0<p≤2/5$ and the following comparison holds, then $R-L>0.007$.])
    #boxnote[$ E_p (v)≤E_p (v_0)+ p(1-p)^2/20000. $]
    #v(7pt)
    #b([若还有 $p≤1/4$，则 $R-L>0.19$ 且 $L<0.499<0.501<R$。最优布局由紧致性及连续性存在，必然满足比较条件。证明不要求布局靠近 $v_0$。],[If also $p≤1/4$, then $R-L>0.19$ and $L<0.499<0.501<R$. A minimizer exists by compactness and continuity and satisfies the comparison. No proximity to $v_0$ is assumed.])
    #small[Lean · shared17, optimal17, quarter_core17]

    #pagebreak()
    #top(b([2　为什么只剩六种配对],[2　Why six pairings remain]))
    #b([沿路径排序六个端点，重合时任选相容的次序。最左端点有五种配对选择，下一未配对端点有三种，故共有 $5 times 3 times 1=15$ 种。],[Order the six endpoints along the path, breaking ties consistently. The leftmost endpoint has five possible partners and the next unpaired endpoint has three. This gives $5 times 3 times 1=15$ pairings.])
    #b([由 $R>L$，所有左端点严格排在所有右端点之前。按左端点次序命名 A、B、C，右端点只有 $3!$ 种排列。下图列出了全部情况。],[Since $R>L$, every left endpoint precedes every right endpoint strictly. Name the chords A, B, C by left endpoint order. The right endpoints have only $3!$ permutations. These are all shown below.])
    #image("orders.svg",width:100%)
    #small[#b([图 2　每个字母出现两次，代表同一条弦的两个端点。弧线交叉处没有连接。阴影仅标示第三和第四个坐标之间的位置。],[Figure 2. Each letter appears twice and pairs the ends of a chord. Arc crossings do not connect. Shading marks the gap between the third and fourth coordinates.])]
    #sec(b([这一步排除了什么],[What the reduction excludes]))
    #b([例如 ABACBC 在第三个位置已经闭合了 A，此时 C 尚未开始，因此不可能有正长度公共区间。这个排除理由也适用于首尾仅接触的情况。],[For example, ABACBC closes A at the third position before C starts. A common interval of positive length is impossible. The exclusion also applies if the two spans merely touch.])
    #b([六种次序仍然允许端点重合。图 2 不能判定最优布局恰有四个不同的点，也不保证每种次序都能达到最优。],[The six orders still allow ties. The reduction neither determines the number of distinct optimal sites nor guarantees optimality in each order.])
    #small[Lean · sort_error, reduce17, active17, sixOrders17]

    #pagebreak()
    #top(b([3　两条捷径的精确最小值],[3　The sharp two-chord minimum]))
    #b([#tag[定理 2。] 任取两条开通的捷径，允许退化及重合。其平均距离至少为 $B$。下式给出达到下界的一组端点。],[#tag[Theorem 2.] For two open chords, including degeneracies and ties, the mean distance is at least $B$. The following pair attains the bound.])
    $ alpha=(9-2 sqrt(14))/5, quad B=21/25-(14 sqrt(14))/75 approx 0.1415572878. $
    #boxnote[$ (alpha/2,1/2), quad (1/2,1-alpha/2). $]
    #sec(b([从三站布局开始],[Start with three connected sites]))
    #b([记尾段和内段的成本函数为],[Write the tail and interior gap functions as])
    $ t(x)=x^2-2x^3/3, quad m(x)=x^2/2-x^3/4. $
    #b([一条弦 $(a,b)$ 的成本为 $t(a)+m(b-a)+t(1-b)$。将若干站点免费连通后，成本为两端的 $t$ 加上各内段的 $m$ 之和。由第十六篇第 6 节的相邻段公式及 $t(x)+t(1-x)=1/3$ 即得。],[One chord $(a,b)$ costs $t(a)+m(b-a)+t(1-b)$. Connecting sorted sites for free gives the sum of the two tail terms and one $m$ per inner gap, by Paper XVI, Section 6 and $t(x)+t(1-x)=1/3$.])
    #b([三个站点的尾长记为 $l,r$，内段长记为 $y,z$。置 $H=l+r$，$i=(l-r)/2$，$j=(y-z)/2$。展开得],[For three sites with tails $l,r$ and gaps $y,z$, put $H=l+r$, $i=(l-r)/2$, $j=(y-z)/2$. Expansion gives])
    $ C(H)+2(1-H)i^2+(1+3H)j^2/4, $
    $ C(H)=(-5H^3+27H^2-15H+9)/48. $
    #b([由 $5alpha^2-18alpha+5=0$，有 $C(alpha)=B$，并且],[Using $5alpha^2-18alpha+5=0$ gives $C(alpha)=B$ and])
    $ C(H)-B=(H-alpha)^2 (27-5H-10alpha)/48 ≥ (H-alpha)^2/3. $
    #small[Lean · Shape17, attain17]

    #pagebreak()
    #top(b([4　由网络距离求双弦成本],[4　Computing the two-chord cost]))
    #b([先处理分离的两条弦 $(a,b),(c,d)$，其中 $a≤b≤c≤d$。两条弦的节省量相加，因为在 $b,c$ 之间的切点两侧，距离按段相加。故总成本是两个单弦成本之和减 $1/3$。],[For separated chords $(a,b),(c,d)$ with $a≤b≤c≤d$, savings add. Distances across a cut between $b$ and $c$ add from either side. The cost is the sum of the single costs minus $1/3$.])
    #b([取 $e=max(b,min(c,1/2))$。保持弦长，将 $b,c$ 分别移至 $e$。每条移动弦的中点更靠近 $1/2$。长为 $h$、中点为 $q$ 的单弦成本中，仅 $2h(q-1/2)^2$ 随位置变化。因此成本不升，归入第 3 节的三站情形。],[Move $b,c$ to $e=max(b,min(c,1/2))$ by translating the chords without changing their lengths. Each moved midpoint approaches $1/2$. For length $h$ and midpoint $q$, the only position-dependent term is $2h(q-1/2)^2$. This reduces to Section 3 without increasing cost.])
    #sec(b([其余两种次序的积分],[Integration for the two other orders]))
    #b([按次序切出五段，长度依次为 $l,x,y,z,r$。弦端点的站名为 ABAB 或 ABBA。同一站距离为零，异站距离 $s$ 等于相邻异站间隙的最小值。两条尾段的自由端距离按尾长相加。],[Cut into five segments of lengths $l,x,y,z,r$. Label the chord endpoints ABAB or ABBA. Distances within a site vanish. Between sites the distance $s$ is the shortest adjacent gap joining different labels. Add the tail lengths for free outer ends.])
    #b([对长 $u$、两端网络距离 $h$ 的一段，自身贡献 $u^3/3-(u-h)^3/12$。对长 $u,v$、端点距离矩阵为 $mat(A,B;C,D)$ 的两段，设],[One segment of length $u$ and endpoint distance $h$ contributes $u^3/3-(u-h)^3/12$. For two segments of lengths $u,v$ with endpoint distance matrix $mat(A,B;C,D)$ put])
    #text(size:13.2pt)[
    $ J(u,A,B)=u^2/4+u(A+B)/2-(A-B)^2/4, $
    $ q=u/2+(C+D-A-B)/4, quad f=A-B, quad g=C-D. $]
    #b([第十六篇第 4 节给出的单向贡献为],[The ordered integral from Paper XVI, Section 4 is])
    #text(size:12.9pt)[
    $ (u v^2)/4+v/2 (J(u,A,C)+J(u,B,D))-(q f^2+(u-q)g^2-|f-g|^3/12)/4. $]
    #small[Lean · Separate17, Rect16, Cells16, Data17]

    #pagebreak()
    #top(b([5　交叉与嵌套的精确表达式],[5　Exact crossing and nesting formulas]))
    #b([将上页的五个自身积分与二十个有向矩形积分相加。设 $H=l+r$，$i=(l-r)/2$，且 $l+x+y+z+r=1$。以下等式在间隙为零或最短间隙并列时也成立。],[Sum five diagonal integrals and twenty ordered rectangles from the preceding page. Put $H=l+r$ and $i=(l-r)/2$, with $l+x+y+z+r=1$. The identities allow zero lengths and ties for the minimum gap.])
    #sec(b([ABAB　交叉],[ABAB　Crossing]))
    #b([此时 $s=min(x,y,z)$。从三个间隙中删去一个最小值，余下两数之差的一半记为 $j$。按 $s$ 的幂合并各项后，成本为],[Here $s=min(x,y,z)$. Delete one minimum from the three gaps and let $j$ be half the difference of the other two. Collecting powers of $s$ gives the cost])
    #text(size:14pt)[
    $ D_X &= C(H)+2(1-H-s)i^2+(1+3H+s)j^2/4 \
          &quad + s/16 (H^2+(6-5s)H+11s^2-7s+1). $]
    #b([例如若 $s=y$，则 $x+z=1-H-s$，$x-z=2j$。其余两个分支仅交换间隙名称。],[For instance, if $s=y$ then $x+z=1-H-s$ and $x-z=2j$. The other two branches permute the gap names.])
    #sec(b([ABBA　嵌套],[ABBA　Nesting]))
    #b([中间间隙 $y$ 两端属于同一站。故 $s=min(x,z)$，取 $j=(y-max(x,z))/2$。此处 $j$ 的符号会影响结果。],[The two ends of the middle gap $y$ belong to the same site. Thus $s=min(x,z)$ and $j=(y-max(x,z))/2$. The sign of $j$ matters here.])
    #text(size:14pt)[
    $ D_N &= C(H)+2(1-H)i^2+(1+3H)j^2/4 \
          &quad + (j s(5H-1))/4 + s/16 (16H(1-H)+(1-13H)s). $]
    #boxnote[#small[#b([核对代数时，可先按出现顺序写出六个端点间距离。交叉为 $(s,0,s,s,0,s)$，嵌套为 $(s,s,0,0,s,s)$。次序为 $12,13,14,23,24,34$。],[For an algebra check, list distances in order $12,13,14,23,24,34$. Crossing gives $(s,0,s,s,0,s)$ and nesting gives $(s,s,0,0,s,s)$.])]]
    #small[Lean · CellsX17, CellsN17, RawX17, RawN17]

    #pagebreak()
    #top(b([6　双捷径下界的证明],[6　Proof of the sharp bound]))
    #sec(b([交叉情形],[Crossing]))
    #b([有 $H+3s≤1$，故第 5 节中 $i^2,j^2$ 的系数非负。最后一项括号中的二次式满足],[We have $H+3s≤1$. The coefficients of $i^2,j^2$ in Section 5 are nonnegative. For the remaining quadratic use])
    $ 11s^2-7s+1=(22s-7)^2/44-5/44 ≥ -1/8. $
    #b([若 $H≥1/10$，则 $(6-5s)H≥4H$，足以抵消负项，故 $D_X≥C(H)≥B$。若 $H<1/10$，由 $alpha>0.3$ 和第 3 节，得],[If $H≥1/10$, then $(6-5s)H≥4H$ covers the negative term, so $D_X≥C(H)≥B$. If $H<1/10$, use $alpha>0.3$ and Section 3 to obtain])
    $ D_X-B ≥ (H-alpha)^2/3 - s/128 ≥ 1/75-1/384>0. $
    #sec(b([嵌套情形],[Nesting]))
    #b([对 $j$ 配方，得到恒等式],[Completing the square in $j$ gives])
    #text(size:13.8pt)[
    $ 16(1+3H)(D_N-C(H)) &= 32(1+3H)(1-H)i^2 \
       &quad +(2(1+3H)j+(5H-1)s)^2 \
       &quad +16 H s ((1+3H)(1-H)-4H s). $]
    #b([因 $s≤1-H$，最后的括号至少为 $(1-H)^2$。从而 $D_N≥C(H)≥B$。与第 4 节的分离情形合并，已穷尽所有配对。],[Since $s≤1-H$, the last bracket is at least $(1-H)^2$. Therefore $D_N≥C(H)≥B$. Together with the separated case in Section 4, this exhausts the pairings.])
    #boxnote[#b([第 3 节的两条弦取 $H=alpha$ 和 $i=j=0$，恰好达到 $B$，定理 2 得证。特别地，对任意三弦布局都有 $T≥3B>3 times 0.14155$。],[The pair in Section 3 has $H=alpha$ and $i=j=0$, attaining $B$. This proves Theorem 2. In particular, every three-chord layout satisfies $T≥3B>3 times 0.14155$.])]
    #small[Lean · PairForm17, Deterministic17, double_open17]

    #pagebreak()
    #top(b([7　单弦与三弦全开的下界],[7　One and three open chords]))
    #b([单弦长为 $h$ 时，成本至少为 $1/3-h(1-h)/2-h^3/12$。将中点放在 $1/2$ 可取等，且在 $h=2-sqrt(2)$ 处最小，故每条单弦的成本均至少为 $0.19526$。],[A chord of length $h$ costs at least $1/3-h(1-h)/2-h^3/12$. Centering it at $1/2$ gives equality and $h=2-sqrt(2)$ minimizes this expression. Thus each single cost is at least $0.19526$.])
    #sec(b([三组仿射下界],[Three pairs of affine lower bounds]))
    #b([对 $0≤x≤1$，表中每行给出 $t(x)≥k x-f$ 与 $m(x)≥k x-g$。所有常数均按精确有理数使用。],[For $0≤x≤1$, each row gives $t(x)≥k x-f$ and $m(x)≥k x-g$. All entries are exact rational numbers.])
    #tab((1fr,1fr,1fr,1fr,1fr),[$k$],[$f$],[$g$],[$u$],[$v$],
      [0.14688],[0.005692],[0.011750],[0.07981],[0.16806],
      [0.25730],[0.018347],[0.039525],[0.15165],[0.34827],
      [0.28800],[0.023349],[0.051283],[0.17442],[0.42081])
    #b([在 $u,v$ 处展开，$t,m$ 的二次余项系数分别为 $1-4u/3-2x/3≥1/16$ 和 $1/2-v/2-x/4≥1/32$。对余项配方后只需逐行检验],[Expanding at $u,v$, the quadratic remainder coefficients for $t,m$ are $1-4u/3-2x/3≥1/16$ and $1/2-v/2-x/4≥1/32$. Completing squares reduces each row to])
    $ k u-t(u)+4(t'(u)-k)^2≤f, quad k v-m(v)+8(m'(v)-k)^2≤g. $
    #sec(b([三条弦全开],[All three open]))
    #b([将六个端点排序后额外允许它们免费互通。原有路线仍可用，故所得成本为下界。由第 3 节对两条尾段和五个内部间隙使用首行。长度和为 1，故],[Sort all six endpoints and grant free travel between every pair of them. All original routes remain available. Apply the first row to the two tails and five gaps of Section 3. Their lengths sum to one, so])
    $ U ≥ k-2f-5g=0.076746 ≥0.07674. $
    #small[Lean · Shape17, Support17, Sort17, AllOpen17]

    #pagebreak()
    #top(b([8　由端点位置限制单弦成本和],[8　Endpoint constraints on the sum S]))
    #b([取两条不同的弦 $(a,b),(c,d)$，令 $w=b-c$。它可以为负。若 $w≤0$，第 4 节给出两条单弦成本之和至少为 $1/3+B$。若 $w≥0$，对 $t(a),m(b-a),m(d-c),t(1-d)$ 使用第 7 节同一行。余下两项满足],[For distinct chords $(a,b),(c,d)$ let $w=b-c$, possibly negative. If $w≤0$, Section 4 bounds the sum of their single costs below by $1/3+B$. If $w≥0$, apply one row of Section 7 to $t(a),m(b-a),m(d-c),t(1-d)$. The remaining terms satisfy])
    $ t(1-b)+t(c)=1/3-w/2+w^3/6+w(1-b-c)^2/2. $
    #b([因此在 $w≥0$ 时，两条单弦的成本和至少为],[Thus for $w≥0$ the sum of the two costs is at least])
    $ 1/3+k(1+w)-2(f+g)-w/2+w^3/6. $
    #b([用第二行并舍去非负三次项，或在 $0≤w≤0.19$ 上用第三行并取递减式的右端值，再加第三条弦的下界，可得],[Use the second row and drop the nonnegative cubic term. Alternatively use the third row on $[0,0.19]$ and take the right endpoint of the decreasing expression. Adding the third chord’s lower bound gives])
    #boxnote[
      $ S≥0.67014-0.2427 max(0,w), $
      $ w≤0.19 quad ==> quad S≥0.6281. $
    ]
    #v(7pt)
    #b([若决定 $w$ 的两个端点来自同一条弦，则 $w$ 是弦长。此时 $S≥1/3-w(1-w)/2-w^3/12+2 times 0.19526$。用 $w^3≤w^2$，所得二次式加上 $0.2427w$ 后取最小值，仍大于 $0.67014$。当 $w≤0.19$ 时仅保留 $1/3-w/2+2 times 0.19526$ 即足够。],[If both endpoints defining $w$ belong to one chord, $w$ is its length. Then $S≥1/3-w(1-w)/2-w^3/12+2 times 0.19526$. With $w^3≤w^2$, the resulting quadratic plus $0.2427w$ has minimum above $0.67014$. For $w≤0.19$, retaining just $1/3-w/2+2 times 0.19526$ suffices.])
    #small[Lean · Spans17, Limits17]

    #pagebreak()
    #top(b([9　从期望成本推回公共区间],[9　From expected cost to overlap]))
    #b([将第 1 节的 $v_0$ 代入单弦、双弦及连通站点公式。直接有理数计算给出],[Substitute $v_0$ of Section 1 in the single, pair and connected-site formulas. Direct rational evaluation gives])
    $ S_0≤0.59914, quad T_0≤0.49181, quad U_0≤0.13181. $
    #b([令 $r=p/(1-p)$。若成本至多比 $v_0$ 高 $p(1-p)^2 eta$，则消去无弦项，除以 $p(1-p)^2$，由第 6、7 节可知],[Put $r=p/(1-p)$. Suppose the excess over $v_0$ is at most $p(1-p)^2 eta$. Cancel the no-chord term, divide by $p(1-p)^2$, and use Sections 6 and 7. Then])
    $ S &≤ S_0+r(T_0-T)+r^2(U_0-U)+eta \
        &≤ 0.59914+0.06716r+0.05507r^2+eta=:P(r)+eta. $
    #b([取 $eta=1/20000$。当 $p≤2/5$ 时，$r≤2/3$。取第 8 节中的 $w=R-L$。由于 $P(r)+eta<0.67014$，必有 $w>0$，且],[Choose $eta=1/20000$. For $p≤2/5$ we have $r≤2/3$. Set $w=R-L$ in Section 8. Since $P(r)+eta<0.67014$, we get $w>0$ and])
    #boxnote[$ R-L≥(0.67014-P(r)-eta)/0.2427 ≥ 1531/218430 > 0.007. $]
    #sec(b([四分之一概率及以下],[At and below one quarter]))
    #b([此时 $r≤1/3$，故 $S<0.62772$。由第 8 节，$R-L>0.19$。每个单弦成本小于 $0.62772-2 times 0.19526=0.2372$。若某右端点 $b≤0.501$，第 7 节第二行给出的单弦成本下界为],[Now $r≤1/3$ gives $S<0.62772$, so Section 8 forces $R-L>0.19$. Every single cost is below $0.62772-2 times 0.19526=0.2372$. For any right endpoint $b≤0.501$, the second row of Section 7 bounds that cost below by])
    $ 0.2573b-0.057872+t(1-b)≥0.2372. $
    #b([左式在该段的最小值位于端点，比较两端即得矛盾。反射得到左端点限制，定理 1 得证。],[Its minimum on this interval is at an endpoint, giving a contradiction. Reflection treats the left ends and proves Theorem 1.])
    #small[Lean · Compare17, Budget17, Interval17, Region17, Orders17]

    #pagebreak()
    #top(b([10　有限路径图的推论],[10　Finite paths]))
    #b([路径有 $n$ 个顶点，编号为 $0,…,n-1$。选三条互异的非相邻点连边，独立以概率 $1/4$ 开通。原边和开通的捷径均长 1。起终点独立均匀取自顶点。以 $i/n$ 表示顶点 $i$，距离也除以 $n$。],[Use $n$ vertices numbered $0,…,n-1$. Add three distinct edges between nonadjacent vertices, each opening independently with probability $1/4$. Path edges and open shortcuts have unit length. Sample both vertices independently and uniformly. Draw vertex $i$ at $i/n$ and divide distance by $n$.])
    #sec(b([定理 3　任一最优布局的公共区间],[Theorem 3. Every optimal finite layout]))
    #tab((1fr,2.35fr),[#b([顶点数],[Vertices])],[#b([由端点归一化坐标得到的结论],[Conclusion for the normalized endpoints])],
      [$n≥600$],[$R-L>0.004$],
      [$n≥1 400$],[$R-L>0.10$],
      [$n≥55 000$],[$R-L>0.19$],
      [$n≥335 000$],[$R-L>0.19$, $L<0.499$, $R>0.501$])
    #b([这些数值均为充分条件。对 $n≥100$，第十五篇的舍入界将最优离散布局的坐标记为 $v$，给出相应连续模型的比较],[These are sufficient sizes. For $n≥100$ the rounding estimate from Paper XV, applied to the normalized coordinates $v$ of a finite optimum, gives the continuum comparison])
    $ E_(1/4) (v)≤ E_(1/4) (v_0)+(2+6/4)/n. $
    #b([这里已计入将捷径从零成本改为一条边的代价。除以 $p(1-p)^2=9/64$，由第 9 节得],[The estimate includes the cost of replacing free shortcuts by unit edges. Dividing by $p(1-p)^2=9/64$ in Section 9 gives])
    $ S(v)≤P(1/3)+224/(9n). $
    #b([前两行将此式代入第 8 节第一条界。后两行在各自门槛处的上界分别小于 $0.6281$ 和 $0.62772$，依次应用第 8、9 节。],[For the first two rows apply the first bound in Section 8. At the last two thresholds the displayed upper bound falls below $0.6281$ and $0.62772$ respectively. Apply Sections 8 and 9.])
    #small[Lean · improved_rounding, rounded_bound17, grid_core17, global_region17]

    #pagebreak()
    #top(b([11　核验与复现],[11　Verification and reproduction]))
    #b([第十七篇的独立工程使用 Lean 4.19.0 和锁定版本的 Mathlib。在工程目录中运行，第一次使用空构建目录。],[The standalone project uses Lean 4.19.0 and a pinned Mathlib revision. Run from its root with a fresh build directory.])
    #boxnote[#text(size:11pt)[```sh
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir check
python3 -B checks/audit.py
```]]
    #v(5pt)
    #b([前两行核验 185 个本地模块，其中包括前作的 164 个模块及本篇新增的 21 个。351 条公理报告涉及 316 个不同声明，依赖仅见 `propext`、`Classical.choice`、`Quot.sound`。],[The first two commands check 185 local modules, including 164 inherited modules and 21 additions. The 351 axiom reports cover 316 distinct declarations. Only `propext`, `Classical.choice` and `Quot.sound` occur in the reports.])
    #tab((1.12fr,1.35fr),[#b([结论],[Result])],[Lean],
      [#b([双弦下界与取等],[Pair bound and attainment])],[`two_minimum17`],
      [#b([公共区间与次序],[Overlap and orders])],[`shared17`, `active17`],
      [#b([最优布局与有限路径],[Optima and finite paths])],[`quarter_core17`, `grid_core17`],
      [#b([总定理],[Combined theorem])],[`global_region17`])
    #sec(b([独立有理数积分],[Independent rational integration]))
    #b([第三行仅用 Python 标准库。按端点切分正方形，对每个仿射路径费用裁剪出它最小的多边形，在其上积分。程序核对 7 个等距点上允许重合的 210 组有序四元组及其全部三种配对，共 630 例。另检查 15 种配对、3 组坐标与 3 个概率的 135 个组合。连续区域的证明由 Lean 完成。],[The third command uses only the Python standard library. It clips each affine route cost to the polygon where it is minimal and integrates there. The 210 sorted quadruples with repetition on seven grid points give 630 pair cases. The audit also checks 15 pairings at three coordinate sets and three probabilities, giving 135 tests. Lean covers the continuous domains.])
    #small[`CoreMain.lean` · `build-log.txt` · `checks/integration.py` · `checks/audit.txt`]

    #pagebreak()
    #top(b([12　结论与待解问题],[12　Consequences and open questions]))
    #b([当 $p=1/4$ 时，令 $E^*$ 表示三条随机捷径的全局最小成本。由第 1 节及 $S≥3 times 0.19526$、$T≥3 times 0.14155$、$U≥0.07674$，得到下界。上界取第十六篇有理布局的精确成本 $N$。],[Let $E^*$ denote the global minimum for three stochastic chords at $p=1/4$. Use Section 1 with $S≥3 times 0.19526$, $T≥3 times 0.14155$ and $U≥0.07674$ for the lower bound. Use the exact cost $N$ of the rational layout in Paper XVI for the upper bound.])
    #boxnote[$ 0.24410484375≤E^*≤N approx 0.2499918306332471. $]
    #sec(b([差距来自哪里],[Where the gap comes from]))
    #b([分别限制每个开通状态会丢失一条重要信息。不同状态共用同一组六个端点。使某一对弦达到定理 2 下界的布局，未必同时使另两对弦达到下界。全开时，我们还允许六个站点之间额外免费通行。],[Bounding the states separately discards a constraint. All states use the same six coordinates. A layout attaining Theorem 2 for one pair need not do so for both other pairs. In the all-open state we also allowed extra free connections among all six sites.])
    #b([下一步可在图 2 的六种次序内，直接比较三个双弦成本之和，并保留它与 $S$ 的关联。第十六篇局部区域外仍可能有更优的五站或六站布局。忽略弦的标号与整体反射后，全局最优解是否唯一也有待证明。],[A next step is to bound the three pair costs jointly with $S$ within the six orders of Figure 2. Five- and six-site layouts outside the local box of Paper XVI remain possible. Uniqueness up to relabelling and reflection remains unresolved.])
    #sec(b([本系列的前置工作],[Earlier work in this series]))
    #small[
    1. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/c7f12f6a18ba94947a8ceef8d4e687f68c43258f/continuum")[Z. Zhang. Continuum limits and re-entry of optimal shortcut layouts on paths. IX (2026). ↗]
    2. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/fbcc0989362d4f5886ad070a88d0d04d1e3c1cb7/theta")[Z. Zhang. Symmetry breaking and a hub bound for three stochastic shortcuts. XV (2026). ↗]
    3. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/f6763e9d061da4e090c560b43e0c6864eafec5dc/split")[Z. Zhang. Endpoint splitting and strict local optimality for three stochastic shortcuts. XVI (2026). ↗]
    ]
    #v(5pt)
    #small[#b([Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、形式化证明、计算复核、制图和双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, formal proofs, computational checks, figures and bilingual writing. This working manuscript has not been peer reviewed and makes no priority claim.])]

  ]
}
