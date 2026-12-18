#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([57 度摩尔图中 398 点独立集的扩充问题],[Extending independent sets of size 398 in degree-57 Moore graphs])
  set document(title:if zh {"57 度摩尔图中 398 点独立集的扩充问题"} else {"Extending independent sets of size 398 in degree-57 Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 64 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 64]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #set text(size:b(15.5pt,14.8pt))
#set par(leading:b(1.18em,0.96em))
#sub([摘要],[Abstract])
#b([经典霍夫曼界将 57 度直径二摩尔图的独立数限制在 400 以内。对一个相差两点的独立集，我们给出一个扩充判据，并量化不能扩充时的局部偏差。],[The classical Hoffman bound limits the independence number of a degree-57 Moore graph of diameter two to 400. For a set two vertices short of that bound, we give a completion criterion and quantify the local deviations required if completion fails.])
#sub([定理一　扩充判据],[Theorem 1　A completion criterion])
#b([设 $G$ 是这样的图，$S$ 为其中的 398 点独立集，$b_x=|N(x) inter S|$。称包含 $S$ 的 400 点独立集为一次扩充。],[Let $S$ be an independent 398-set in such a graph $G$, and let $b_x=|N(x) inter S|$. A completion is an independent 400-set containing $S$.])
#boxy[#b([存在扩充的充要条件是每个外点 $x$ 都满足 $b_x<=8$。扩充若存在，必唯一，恰由全图中 $b_x=0$ 的点组成。],[A completion exists if and only if every outside vertex satisfies $b_x<=8$. When it exists it is unique, consisting of all vertices with $b_x=0$.])]
#b([能扩充时，2,852 个外点的邻接数分布如下。],[In this case the 2,852 outside vertices have the following distribution.])
#tab((1.7fr,1fr,1fr,1fr,1fr),[$b_x$],[0],[6],[7],[8],b([外点数],[Vertices]),[2],[1],[112],[2,737])
#sub([定理二　不能扩充的必要条件],[Theorem 2　Necessary conditions for failure])
#boxy[#b([若不能扩充，则 $26<=|{x:b_x>8}|<=57$，且所有外点都满足],[If there is no completion, then $26<=|{x:b_x>8}|<=57$, and every outside vertex satisfies])
$ b_x in {1,5,6,7,8,9,10,13}. $]
#note(b([结论均以给定的图和独立集存在为前提。本文未判定不能扩充的情形是否存在。],[The results are conditional on the graph and the initial set. Whether failure of completion can actually occur remains unresolved here.]))
#pagebreak()
#top([1],[从非负偏差到扩充],[From nonnegative deviations to completion])
#b([设 $A$ 为邻接矩阵，$J$ 为全一矩阵。图为非空有限简单无向图，度数 57，相邻点无公共邻点，非相邻异点恰有一个公共邻点。因此有 3,250 个点，且 $A^2+A=J+56 "Id"$。令 $u$ 为 $S$ 的示性向量，取],[Let $A$ be the adjacency matrix and $J$ the all-ones matrix. Our finite nonempty simple graph is 57-regular. Adjacent vertices have no common neighbor, distinct nonneighbors exactly one. Thus the order is 3,250 and $A^2+A=J+56 "Id"$. For the indicator $u$ of $S$, put])
$ d=8 bold(1)-A u-8u. $
#b([在 $S$ 上 $d_x=0$，外点处 $d_x=8-b_x$。由上式与 #prior("55") 的偏差恒等式，],[We have $d_x=0$ on $S$ and $d_x=8-b_x$ outside. The matrix identity and the defect formulas in #prior("55") give])
#boxy[$ A d=2 bold(1)+7d, quad sum_x d_x=130, quad sum_x d_x^2=244. $]
#sub([若偏差非负，必有偏差为 8 的点],[Nonnegativity forces an entry of eight])
#b([反设 $0<=d_x<=7$ 处处成立。若某处 $d_x>=3$，则每个邻点 $y$ 都有 $2+7d_y>=d_x$，故 $d_y>=1$。于是 $2+7d_x>=57$，矛盾。因此偏差只取 0、1、2。由两矩，偏差为 1 的点共 $2 dot 130-244=16$ 个。],[Suppose instead that $0<=d_x<=7$ everywhere. If $d_x>=3$, every neighbor $y$ has $2+7d_y>=d_x$, so $d_y>=1$. This would give $2+7d_x>=57$, impossible. Thus the only values are 0, 1 and 2. The moments give precisely $2 dot 130-244=16$ entries equal to 1.])
#b([选一个 $d_x=1$ 的点。它的邻点偏差和是 9，故至少 48 个邻点偏差为零。每个这样的邻点的邻域偏差和为 2，其中一份来自 $x$，另一份必须来自另一个偏差为 1 的点。这 48 个点互异，否则与 $x$ 共享两个邻点，矛盾。],[Choose $x$ with $d_x=1$. Its neighbors sum to 9, so at least 48 of them have entry zero. Each such neighbor sees total 2, including 1 from $x$ and 1 from another vertex. The 48 other vertices must be distinct by uniqueness of common neighbors. Only 15 are available.])
#sub([利用 399 点结论],[Applying the result at size 399])
#b([偏差为 8 的点可加入 $S$，再由 #prior("55") 的唯一扩充定理达到 400 点。反之，任一扩充外的点在扩充中有八个邻点，故在 $S$ 中有六至八个邻点。扩充恰为零邻接点集，因而唯一。两个新增点不相邻，有一个公共邻点，各有 56 个其他邻点，得到首页的分布。],[An entry 8 lets us add one vertex. The unique extension theorem of #prior("55") then gives a completion. Conversely, each vertex outside any completion has eight neighbors in it, hence six to eight in $S$. The completion is precisely the zero-hit set, proving uniqueness. The added pair has one common neighbor and 56 other neighbors each, proving the displayed counts.])
#pagebreak()
#set text(size:b(15.6pt,15.5pt))
#set par(leading:b(1.22em,1.07em))
#top([2],[负偏差的两步估计],[A two-step estimate for negative deviations])
#b([令 $w_x=max(0,-d_x)$，$W=sum_x w_x$。对任意整数 $d_x$ 都有 $d_x^2-d_x>=w_x^2+w_x>=2w_x$。因两矩之差为 114，],[Set $w_x=max(0,-d_x)$ and $W=sum_x w_x$. For integer $d_x$ we have $d_x^2-d_x>=w_x^2+w_x>=2w_x$. The moments differ by 114, giving])
$ sum_x(w_x^2+w_x)<=114, quad 2W+d_x^2-d_x-2w_x<=114. $
#b([第二个不等式单独保留了 $x$ 的贡献。在 $w_x=a>0$ 处，令 $M=(A w)_x$。因 $w>=-d$ 且无自环，],[The second inequality retains the exact contribution of $x$. At a vertex with $w_x=a>0$ write $M=(A w)_x$. Since $w>=-d$ and there are no loops,])
$ 7a-2<=M<=W-a, quad 2W<=114-a(a-1). $
#b([这已给出 $a<=5$。对每个邻点 $y$ 有],[These inequalities give $a<=5$. At every neighbor $y$,])
$ (A w)_y>=a+(5-a)w_y. $
#b([若 $w_y=0$，邻点 $x$ 提供 $a$。若 $w_y>=1$，则 $(A w)_y>=7w_y-2$，而后一个下界超过或等于所需下界，差为 $(a+2)(w_y-1)$。对邻点求和得到],[If $w_y=0$, the neighbor $x$ contributes $a$. Otherwise $(A w)_y>=7w_y-2$, exceeding the required bound by $(a+2)(w_y-1)>=0$. Summing over neighbors gives])
$ W+56a-M=(A^2 w)_x>=57a+(5-a)M. $
#boxy[$ W>=a+(6-a)M>=a+(6-a)(7a-2). $]
#tab((1.7fr,1fr,1fr,1fr,1fr,1fr),[$a$],[1],[2],[3],[4],[5],b([$W$ 下界],[Lower bound]),[26],[50],[60],[56],[38],b([$W$ 上界],[Upper bound]),[57],[56],[54],[51],[47])
#b([故 $w$ 的正值限于 1、2、5。后两者对 $W$ 的要求互斥，不能同时出现。],[Only 1, 2 and 5 can occur as positive weights. The ranges of $W$ for 2 and 5 are disjoint, so those weights cannot coexist.])
#pagebreak()
#top([3],[外点的数量与邻接数限制],[Counts and restrictions on outside vertices])
#sub([多少点超过八次邻接],[How many vertices exceed eight hits])
#b([现在假设不能扩充。令 $n=|{x:w_x>0}|$。由定理一和上一节，$26<=W<=57$，且 $n<=W$。要控制 $n$ 的下界，必须考虑权重大于 1 的情形。],[Suppose there is no completion. Let $n=|{x:w_x>0}|$. By Theorem 1 and Section 2, $26<=W<=57$ and $n<=W$. For a lower bound on $n$ we must account for weights exceeding 1.])
#b([当 $W<38$ 时，正权重均为 1，故 $n=W$。当 $38<=W<50$ 时，正权重只能取 1、5。对这两个数 $w^2+w=7w-5$。若 $W>=50$，正权重只能取 1、2，对它们有 $w^2+w=4w-2$。分别求和得到],[When $W<38$ all positive weights are 1 and $n=W$. If $38<=W<50$ they are 1 or 5, both satisfying $w^2+w=7w-5$. If $W>=50$ they are 1 or 2, both satisfying $w^2+w=4w-2$. Summing gives])
$ 38<=W<50 &  quad => quad 7W-5n<=114  quad => quad n>=31, \
 W>=50 &  quad => quad 4W-2n<=114  quad => quad n>=43. $
#sub([排除邻接数为二、三、四的点],[Excluding two, three and four hits])
#b([取 $d_x=c>=3$。对邻点 $y$，$w+d$ 在 $x$ 处为 $c$ 且处处非负，故 $(A w)_y>=c-2-7d_y$。由 $c<=8$，若 $d_y<=0$ 则此下界至少为 $(c-2)(1-d_y)$。若 $d_y>=1$，后式非正。两种情形都可求和，得到],[Take $d_x=c>=3$. At a neighbor $y$ we have $(A w)_y>=c-2-7d_y$, since $w+d$ is nonnegative and equals $c$ at $x$. For $d_y<=0$ this bound is at least $(c-2)(1-d_y)$ because $c<=8$. For $d_y>=1$ the latter expression is nonpositive. Summing in both cases gives])
$ W>=(A^2 w)_x>=(c-2)(55-7c). $
#b([这里 $w_x=0$，所以 $W=(A^2 w)_x+(A w)_x$。将下界与第 2 节的 $W<=57-c(c-1)\/2$ 比较。],[Here $w_x=0$, so $W=(A^2 w)_x+(A w)_x$. Compare with $W<=57-c(c-1)\/2$ from Section 2.])
#tab((1.7fr,1fr,1fr,1fr,1fr,1fr),[$c$],[3],[4],[5],[6],[7],b([$W$ 下界],[Lower bound]),[34],[54],[60],[52],[30],b([$W$ 上界],[Upper bound]),[54],[51],[47],[42],[36])
#b([由此排除 $c=4,5,6$。不能扩充还排除了 $c=8$。结合负偏差的取值，定理二得证。],[Thus $c=4,5,6$ are impossible. Failure of completion excludes $c=8$. Together with Section 2 this proves Theorem 2.])
#pagebreak()
#set text(size:b(15.2pt,15.1pt))
#set par(leading:b(1.15em,0.98em))
#top([4],[核验范围与未决问题],[Verification and the remaining question])
#b([Lean 4.19.0 从摩尔图和独立集的条件出发，复用 #prior("55") 的 399 点扩充定理、偏差矩与带权两步恒等式。程序沿用第 55 篇的偏差函数名 #code[gap399]，其定义适用于任意点集。],[The Lean 4.19.0 proofs start from the graph and independent set hypotheses. They reuse the extension theorem at size 399, the two moments and the weighted two-step identity from #prior("55"). The function #code[gap399] inherited from that paper is defined for sets of any size.])
#tab((1.1fr,1.6fr),b([结论],[Result]),b([Lean 入口],[Lean declaration]),b([排除小偏差],[Small entries]),[#code[Moore.exclude_low398]],b([扩充判据],[Completion criterion]),[#code[Moore.complete_iff398]],b([负偏差限制],[Negative entries]),[#code[Moore.negative_values398]],b([超出八次的点数],[Count above eight]),[#code[Moore.high_count398]],b([外点邻接数],[Allowed hit counts]),[#code[Moore.unextendible_hits398]])
#b([首页的频数表由扩充后的两个新增点直接计数。独立的 Python 程序在外点上枚举整数偏差频数向量。对 $d$ 不等于 0 或 1 的各项，按总量 $sum d(d-1)=114$ 枚举，再由第一矩与外点数确定其余两项。],[The opening table follows by counting at the two added vertices. An independent Python program enumerates integer histograms of the outside deviations. It allocates $sum d(d-1)=114$ among entries other than 0 and 1. The first moment and the outside count determine the last two frequencies.])
#b([仅用两矩得到 166,039 个向量。要求至少一个负偏差、没有偏差 8，并施加第 2、3 节的两步不等式后，剩余 184 个向量。频数表与枚举数字未单独形式化。],[The moments alone allow 166,039 histograms. Requiring a negative entry, excluding the value 8 and applying the two-step inequalities of Sections 2 and 3 leaves 184 histograms. The table and enumeration totals are separate from the formal proofs.])
#boxy[#b([这些频数仍须满足逐点邻接关系。能否全部排除，本文没有解决。],[Realizability still requires the individual adjacency constraints. We leave open whether every remaining histogram can be excluded.])]
#note(b([经典界与 400 点情形的背景见下列综述第 3 节。],[For the classical bound and the case of 400 vertices see Section 3 of the following survey.]))
#text(size:11.8pt)[C. Dalfó (2019). #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph]. _Linear Algebra and its Applications_ 569, 1–14.]
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
