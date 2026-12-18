#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([紧交换两侧的整数矩不等式],[Integer moment inequalities across a tight exchange])
  set document(title:if zh {"紧交换两侧的整数矩不等式"} else {"Integer moment inequalities across a tight exchange"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 77 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 77]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，沿一次紧交换考察第三个 400 点独立集。两侧交数满足一族整数不等式，可以排除实数平方估计仍允许的情形。],[In a hypothetical degree-57 Moore graph consider a third independent 400-set across a tight exchange. Its two intersection counts obey integer inequalities that can rule out equality in a real quadratic estimate.])

#sub([可用的点与邻接数],[Available points and incidence counts])
#b([设 $S,T,R$ 都是 400 点独立集，$d(S,T)=57$，距离按新增点计。令 $C=R inter (T without S)$，$P=(S without T) without R$。依 #prior("74") 记 $c$ 为 $C$ 的大小，$p$ 为 $R$ 在 $S without T$ 中的点数。于是 $P$ 有 $57-p$ 个点。],[Let $S,T,R$ be independent 400-sets with $d(S,T)=57$, counting additions. Set $C=R inter (T without S)$ and $P=(S without T) without R$. As in #prior("74"), let $c$ count $C$ and $p$ count $R$ in $S without T$. Thus $P$ has $57-p$ points.])

#boxy[#b([整数矩界　每个非负整数 $k$ 都给出一个必要条件。],[Integer moment bound　Every nonnegative integer $k$ gives a necessary condition.])]
$ 16k c <= c(c-1)+k(k+1)(57-p). $
#b([交换 $S,T$ 的角色，得到另一个方向的条件。该式可对每组交数单独选择 $k$，对母图没有额外的对称性要求。],[Interchanging $S,T$ gives the reverse condition. One may choose $k$ separately for each pair of counts without any extra symmetry assumption.])

#sub([临界例子],[A boundary case])
#b([取 $c=7,p=25$。56 次关联分给 32 点。柯西不等式给出平方和下界 98，恰等于下一页的上界。但 $k=1$ 给出 $112<=106$，排除此例。],[Take $c=7,p=25$. Distribute 56 incidences over 32 points. Cauchy gives a lower bound of 98 on their square sum, equal to the upper bound below. Yet $k=1$ requires $112<=106$, excluding this case.])

#pagebreak()
#top([1],[整数修正的证明],[Proof of the integer correction])
#b([记 $f(z)$ 为 $z$ 在 $C$ 中的邻点数。每个 $C$ 中的点在 $S$ 内有八个邻点。它们不属于 $T$ 或 $R$，因为这两个集合都是独立集。因此],[Write $f(z)$ for the number of neighbors in $C$. Each point of $C$ has eight neighbors in $S$. None belong to $T$ or $R$ by independence. Hence])

$ sum_(z in P) f(z)=8c. $
#b([每对不同的 $C$ 中的点在全图只有一个公共邻点。按有序对计数，限制到 $P$ 后得到],[Each pair of distinct points of $C$ has exactly one common neighbor in the graph. Count ordered pairs and restrict to $P$ to obtain])

$ sum_(z in P) f(z)(f(z)-1) <= c(c-1). $
#b([对任何整数 $f$，相邻整数之间没有整数，故 $(f-k)(f-k-1)>=0$。将它展开，在 $P$ 上求和，再用上面两式，便得到所需的界。],[Since no integer lies strictly between consecutive integers, $(f-k)(f-k-1)>=0$. Expand, sum over $P$ and apply both counts to obtain the bound.])

$ sum_(z in P) f(z)^2 <= c(c-1)+8c. $
#b([在临界例子中，平方和达到 98 就要求每点有 $7/4$ 个邻点。整数界则要求平方和至少为 104。],[In the boundary case equality at 98 would require $7/4$ neighbors per point. The integer bound instead forces a square sum of at least 104.])

#note(b([Lean 用全图二阶矩扣除可用集合外的贡献。独立程序检查 7 度模型的 150,000 组三元组及四个整数参数，并列出 57 度若干距离的候选交数。],[Lean subtracts exterior contributions from the global second moment. The script tests four slopes on 150,000 degree-seven triples and lists candidates at selected degree-57 distances.]))
#code("Trade.slope77")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
