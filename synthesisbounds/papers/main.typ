#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([紧交换森林的分支上界],[Branching bounds for the tight exchange forest])
  set document(title:if zh {"紧交换森林的分支上界"} else {"Branching bounds for the tight exchange forest"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 80 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 80]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，每个 400 点独立集至多有 400 个紧邻集。如果从它出发存在不立即折返的两步紧交换，则至多有 363 个。],[Every independent 400-set of a hypothetical degree-57 Moore graph has at most 400 tight neighbors. The bound drops to 363 if a two-step tight walk without immediate reversal starts there.])

#sub([从深度到分支数],[From depth to branching])
#b([紧交换的两端各有 57 点不在另一端。由 #prior("79")，紧交换图是森林，每个分量直径至多为五。现在固定一个顶点 $S$，任取其 $t$ 个不同紧邻集组成族 $F$。],[A tight exchange has 57 points on each side of the difference. By #prior("79") the exchange graph is a forest with component diameters at most five. Fix a vertex $S$ and a family $F$ of any $t$ distinct neighbors.])

#b([记 $O=V without S$，它有 2850 个点。对 $x in O$，记 $f(x)$ 为包含 $x$ 的族中成员数。每个新增集大小为 57，由 #prior("74")，两个不同新增集恰交于一点。按成员和有序成员对计数得],[Write $O=V without S$, of size 2850. For $x in O$ let $f(x)$ count family members containing $x$. Each addition set has size 57 and two different ones meet once by #prior("74"). Counting members and ordered pairs gives])

$ sum_(x in O) f(x)=57t, quad sum_(x in O) f(x)^2=57t+t(t-1). $
#b([由柯西不等式，$(57t)^2 <= 2850t(t+56)$。整理得 $399t^2<=159600t$，故 $t<=400$。],[Cauchy gives $(57t)^2 <= 2850t(t+56)$. Thus $399t^2<=159600t$ and $t<=400$.])

#boxy[#b([若某点有至少 364 个紧邻集，则每个邻集都只能原路返回，整个分量是一颗星。],[If a vertex has at least 364 neighbors, every neighbor can only return. The whole component is a star.])]
#pagebreak()
#top([1],[两步见证限制频数],[A two-step witness limits incidences])
#b([设 $S,T,R$ 依次紧邻，$R!=S$。令 $Y=R without S$，有 105 点。由 #prior("74")，$T without S$ 与 $Y$ 重合 49 点。对任意其他紧邻集 $U$，#prior("78") 在距离 105 的一行给出交数 49 或 1。],[Take consecutive tight neighbors $S,T,R$ with $R!=S$. Let $Y=R without S$, of size 105. By #prior("74"), $T without S$ meets $Y$ in 49 points. For any other neighbor $U$ of $S$, the row for 105 in #prior("78") gives 49 or one.])

#b([由 #prior("76")，两个交数之和至多 58，因此其他邻集只能取一。即使 $T$ 不在 $F$ 中，仍有],[By #prior("76") two such counts sum to at most 58. Hence all others give one. Even if $T$ is absent from $F$, we have])

$ a=sum_(x in Y) f(x)<=t+48, quad sum_(x in O without Y) f(x)=57t-a. $
#b([对整数 $u$，使用 $(u-k)(u-k-1)>=0$。在 $Y$ 上取 $k=3$，其余 2745 点取 $k=7$。两段平方和下界相加得],[Apply $(u-k)(u-k-1)>=0$ to integer frequencies. Choose $k=3$ on $Y$ and $k=7$ on the remaining 2745 points. Combining the two lower bounds gives])

$ t(t+56)>=7a+15(57t-a)-12 dot 105-56 dot 2745 $
$ >= 847t-155364. $
#b([即 $(t-363)(t-428)>=0$。第一步已得 $t<=400$，故 $t<=363$。取全部紧邻集即为度数上界。],[Equivalently $(t-363)(t-428)>=0$. Since $t<=400$, we get $t<=363$. Taking all neighbors proves the degree bound.])

#pagebreak()
#top([2],[边界与分量规模],[Boundary cases and component size])
#b([下表把精确的平方和与两段整数下界比较。363 时两者相等，这只说明该估计在此处停止。],[The table compares the exact square sum with the two-part integer bound. Equality at 363 indicates where the estimate stops.])

#tab((1fr,2fr,2fr),[$t$],[$t(t+56)$],[$847t-155364$],[363],[152097],[152097],[364],[152880],[152944],[400],[182400],[183436])
#sub([推论与证明],[Corollary and proof])
#b([一个分量至多有 262,814 个顶点。星形分量至多 401 点。若分量不是星形，每个点都能开始不折返的两步游走，故最大度至多 363。],[A component has at most 262,814 vertices. Stars have at most 401. In a nonstar tree every vertex starts a two-step walk without immediate reversal, so the maximum degree is at most 363.])

#b([取最长路。若长度为四，从中点出发至多两层，共至多 $1+363^2$ 点。若长度为三或五，删去中央边，两侧从各自端点出发至多两层。否则通向另一侧最远端的路会更长。每层向外至多分出 362 支，故总数至多],[Choose a longest path. At length four there are at most two layers from its midpoint, giving at most $1+363^2$ vertices. At length three or five delete the central edge. Each half has depth at most two from its endpoint, since otherwise a path to the opposite far end would be longer. There are at most 362 children per vertex. Thus the total is at most])

$ 2(1+362+362^2)=262814. $
#note(b([Lean 核验频数矩和两条度数界。分量规模是文中的树计数推论。程序复算临界值，并对 7 度图的 100 个基点验证矩公式。未证明上界可达。],[Lean verifies the moments and both degree bounds. The component estimate is a paper corollary. The script checks boundary values and the analogous moments at 100 degree-seven bases. Attainment is open.]))
#code("Trade.moments80 · degree80 · branching80")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
