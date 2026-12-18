#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([摩尔图任意点集的邻接矩与割边界],[Neighborhood moments and cuts in Moore graphs])
  set document(title:if zh {"摩尔图任意点集的邻接矩与割边界"} else {"Neighborhood moments and cuts in Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 18 日],[WORKING MANUSCRIPT   /   18 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(13.6pt,14.1pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(0.93em,0.72em),justify:true,spacing:0.86em)
  show math.equation.where(block:true): set block(above:0.85em,below:0.85em)
  let sub(c,e)=block(above:14pt,below:10pt,inset:(top:6pt,bottom:4pt),sans(b(c,e),sz:12.7pt))
  let top(i,c,e) = block(above:0pt,below:19pt, [#sans(i,sz:17pt)#h(12pt)#sans(b(c,e),sz:17.4pt,color:deep)])
  let boxy(it)=block(width:100%,fill:rgb("#edf6f5"),stroke:(left:2.4pt+teal),inset:(x:12pt,y:10pt),above:12pt,below:12pt,it)
  let tab(n,..items) = block(width:100%,above:12pt,below:12pt,{
    set text(size:b(13pt,13pt))
    table(columns:n,inset:9pt,align:center+horizon,stroke:(x,y)=>(bottom:.45pt+linecol),fill:(x,y)=>if y==0 {rgb("#e1f0ee")},..items)
  })
  let note(body)=block(above:7pt,below:10pt,inset:(top:7pt),text(size:b(11.8pt,12pt),fill:teal,body))
  let code(body)=text(font:"DejaVu Sans Mono",size:11.1pt,fill:teal,body)
  let repo="https://github.com/zzj1108/stochastic-shortcuts-on-a-path/"
  let prior(n)=link(repo+"blob/main/papers/"+n+".md",text(fill:teal,b([第 #n 篇],[Paper #n])))
  [
  #sans(b([组合数学  /  网络优化   ·   第 54 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 54]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #set text(size:b(14.8pt,15pt))
#set par(leading:b(1.12em,1.05em))
  #sub([摘要],[Abstract])
#b([给定顶点集 $S$，有多少条边恰有一个端点在其中？对直径二摩尔图，我们先由两步路计数得到邻接数的前两阶矩。对于假设存在的 57 度摩尔图，再用整数约束收紧两侧的割边界，并给出逐点的等号判据。],[How many edges have exactly one endpoint in a chosen vertex set? In a diameter-two Moore graph we count short paths to compute two neighborhood moments. For a hypothetical degree-57 graph we use integrality to sharpen both cut bounds and characterize equality vertex by vertex.])
#sub([定理　带余数修正的割边界],[Theorem　Cut bounds with remainder terms])
#b([设 $G$ 是 57 度直径二摩尔图。对任意点集 $S$，令 $s=|S|$，割边数为 $c$。置 $D=s(3250-s)$，取最小非负余数],[Let $G$ be a degree-57 Moore graph of diameter two. For any vertex set $S$, write $s=|S|$ and let $c$ count edges crossing its cut. Put $D=s(3250-s)$ and take least nonnegative remainders])
$ r=s mod 50, quad t=s mod 65. $
#boxy[
$ (3D+10 t(65-t))/195 <= c <= (3D-13 r(50-r))/150. $
]
#b([记 $b_x=|N(x) inter S|$，$I_x$ 表示 $x$ 是否在 $S$ 内，取 0 或 1。下界取等当且仅当每个 $b_x-7I_x$ 都是 $s/65$ 向上或向下取整的值。上界取等当且仅当每个 $b_x+8I_x$ 都是 $s/50$ 向上或向下取整的值。],[Let $b_x=|N(x) inter S|$ and let $I_x$ indicate membership in $S$. Lower equality holds exactly when each $b_x-7I_x$ is the floor or ceiling of $s/65$. Upper equality holds exactly when each $b_x+8I_x$ is the floor or ceiling of $s/50$.])
#note(b([等号指上式的实数端点。若端点本身不是整数，等号不可能成立。本文不假设存在达到任一端点的点集。],[Equality refers to the displayed real endpoints. A nonintegral endpoint cannot be attained. The theorem does not assume the existence of extremizing sets.]))
#pagebreak()
#set text(size:b(15pt,15.1pt))
#set par(leading:b(1.17em,1.06em))
#top([1],[邻接数与两步路],[Neighbor counts and two-step walks])
#b([设 $G$ 为有限非空简单无向图，各点的度数均为 $k>=2$。相邻点没有公共邻点，非相邻异点恰有一个公共邻点。以任一点为根，第一层有 $k$ 个点，第二层有 $k(k-1)$ 个点。全图点数为 $n=k^2+1$。],[Take a finite nonempty simple undirected graph $G$, regular of degree $k>=2$. Adjacent vertices have no common neighbor, while distinct nonneighbors have exactly one. From any root there are $k$ vertices in the first layer and $k(k-1)$ in the second, giving $n=k^2+1$ vertices.])
#sub([局部恒等式],[A local identity])
#b([对每个 $x$，数从 $x$ 到 $S$ 中顶点的一步和两步游走。终点异于 $x$ 时恰有一条。若 $x in S$，还须计入 $k$ 条原路折返的游走。这给出],[Count walks of one or two steps from $x$ to $S$. Every target other than $x$ occurs exactly once. When $x in S$, there are also $k$ two-step returns to $x$. Hence])
$ b_x + sum_(y in N(x)) b_y=s+(k-1) I_x. $
#b([若 $A$ 为邻接矩阵，$J$ 为全一矩阵，这就是经典关系 $A^2+A=J+(k-1)"Id"$ 作用在示性向量上的结果。],[For the adjacency matrix $A$ and all-ones matrix $J$, this is the classical relation $A^2+A=J+(k-1)"Id"$ applied to the indicator vector.])
#sub([全图的两个矩],[Two global moments])
#b([令 $B=sum_(x in S) b_x$，即内部边数的两倍。逐边计数得到第一式。对局部恒等式在 $x in S$ 上求和，每个 $b_y$ 被数了 $b_y$ 次，由此得第二式。],[Write $B=sum_(x in S) b_x$, twice the internal edge count. Counting incidences gives the first identity. Sum the local formula over $x in S$ for the second. Each $b_y$ in the neighbor sum occurs $b_y$ times.])
#boxy[
$ sum_x b_x &= k s = B+c, \
sum_x b_x^2 &= s(s+k-1)-B. $
]
#sub([例　一个顶点的邻域],[Example　One neighborhood])
#b([取 $S=N(v)$。此时 $b_v=k$，$S$ 内各点的邻接数为零，剩余 $k(k-1)$ 个顶点各有一个邻点在 $S$ 内。第二矩为 $k^2+k(k-1)$，正好对应 $s=k$ 和 $B=0$。],[Take $S=N(v)$. Then $b_v=k$, the counts vanish on $S$ and each of the remaining $k(k-1)$ vertices has one neighbor in $S$. The second moment is $k^2+k(k-1)$, agreeing with $s=k$ and $B=0$.])
#pagebreak()
#top([2],[平方和与整数修正],[Squares and integer corrections])
#b([以下取 $k=57$，故 $n=3250$。定义 $z_x=u(b_x+a I_x)-s$。展开平方，利用 $I_x^2=I_x$ 及前页两式，得],[Now take $k=57$, so $n=3250$. Set $z_x=u(b_x+a I_x)-s$. Expand the square using $I_x^2=I_x$ and the preceding moments to obtain])
$ sum_x z_x &= s(u(57+a)-n), \
sum_x z_x^2 &= u^2 [s(s+56+a^2)+(2a-1)B] \
&quad -2u s^2(57+a)+n s^2. $
#b([代入 $B=57s-c$。取下表参数，第一矩均为零，第二矩化为割边数的一次式。],[Substitute $B=57s-c$. With the two parameter choices below the first moment vanishes and the second is affine in the cut size.])
#tab((1fr,1fr,2.5fr,2fr),[$a$],[$u$],[$sum_x z_x^2$],b([余数 $w$],[Remainder $w$]),[$8$],[$50$],[$750(D-50c)$],[$r$],[$-7$],[$65$],[$975(65c-D)$],[$t$])
#sub([格点上的最小平方和],[A lower bound on a lattice])
#b([写 $s=u q+w$。则 $z_x+w=u v_x$，其中 $v_x=b_x+a I_x-q$ 是整数。相邻整数的乘积非负，故],[Write $s=u q+w$. Then $z_x+w=u v_x$, where $v_x=b_x+a I_x-q$ is an integer. The product of consecutive integers is nonnegative, so])
$ (z_x+w)(z_x+w-u)=u^2 v_(x)(v_x-1)>=0. $
#b([求和并用 $sum_x z_x=0$，得到 $sum_x z_x^2>=n w(u-w)$。等号要求所有 $v_x$ 为 0 或 1。若 $w=0$，由零和可知所有 $v_x$ 均为 0。将此界分别代入表中两行，即得定理。],[Sum and use $sum_x z_x=0$ to obtain $sum_x z_x^2>=n w(u-w)$. Equality requires every $v_x$ to be 0 or 1. For $w=0$ the zero sum forces every $v_x$ to vanish. Applying this to the two rows proves the theorem.])
#pagebreak()
#set text(size:b(14.6pt,14.7pt))
#set par(leading:b(1.12em,0.97em))
#top([3],[数值影响与核验],[Numerical effect and verification])
#b([仅用平方和非负得到 $D/65<=c<=D/50$。下表按整数向内取整，对比余数修正前后的必要区间。],[Nonnegativity alone gives $D/65<=c<=D/50$. The table compares necessary intervals before and after the remainder correction, rounding endpoints inward to integers.])
#tab((1fr,2.3fr,2.3fr),[$s$],b([基础界],[Basic]),b([整数修正],[Corrected]),[399],[17,501 – 22,750],[17,527 – 22,746],[401],[17,577 – 22,848],[17,607 – 22,844],[1,625],[40,625 – 52,812],[40,625 – 52,758])
#b([例如 $s=401$ 时，内部边数为 $(57s-c)/2$，基础界给出至少 5 条，修正后至少 7 条。这只是必要条件，未断言恰有 7 条的构造存在。],[At $s=401$ the number of internal edges is $(57s-c)/2$. The basic bound requires at least five, while the correction requires at least seven. This is a necessary condition. Attainment of seven remains unproved here.])
#sub([核验与背景],[Verification and context])
#b([Lean 4.19.0 核验了两个矩、平方和恒等式和带等号条件的修正界，入口为 #code[Moore.rounded_cut57]。独立程序对五边形和彼得森图的所有点集、霍夫曼–辛格尔顿图的 510 个样本复算矩，并对 57 度的全部 3,251 个点集大小检查边界算术。],[Lean 4.19.0 checks the moments, square identities and corrected inequalities with equality tests in #code[Moore.rounded_cut57]. Independent code tests every subset of the pentagon and Petersen graph, 510 samples on the Hoffman–Singleton graph, and the endpoint arithmetic at all 3,251 sizes for degree 57.])
#note(b([强正则图的基本恒等式见文献 1。利用相邻整数乘积非负的相关方法见文献 2。],[For the strongly regular graph identities see 1. For related use of consecutive integer factors see 2.]))
#block({
  set text(size:11.6pt)
  set par(justify:false,leading:.55em,spacing:.6em)
  [1. A. E. Brouwer & H. Van Maldeghem (2022). #link("https://www.cambridge.org/core/books/strongly-regular-graphs/DDAB43256A32177837C0BE6AF647CC8B")[_Strongly Regular Graphs_]. Cambridge University Press.

  2. P. J. Cameron & L. H. Soicher (2007). #link("https://doi.org/10.1112/blms/bdm034")[Block intersection polynomials]. _Bull. London Math. Soc._ 39, 559–564.]
})
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
