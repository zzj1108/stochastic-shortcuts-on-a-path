#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三步交换确定的一条母图边],[An ambient edge determined by three tight exchanges])
  set document(title:if zh {"三步交换确定的一条母图边"} else {"An ambient edge determined by three tight exchanges"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXXIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 84 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 84]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，连续三步不立即折返的紧交换确定一条母图边。它的两个端点分别由前两步和后两步独立确定。],[Three tight exchanges without immediate reversal in a hypothetical degree-57 Moore graph determine an ambient edge. Its endpoints are specified separately by the first and last two steps.])

#sub([交替出现的点],[Alternating vertices])
#b([设 $A,B,C,D$ 是依次紧邻的 400 点独立集，每步增加 57 点，且 $A!=C,B!=D$。由 #prior("74")，下面两个集合各含一点。],[Let $A,B,C,D$ be consecutive independent 400-sets, adding 57 points at each step, with $A!=C,B!=D$. By #prior("74") the following sets are singletons.])

$ {x}=A inter (C without B), quad {y}=B inter (D without C). $
#boxy[#b([定理　$x$ 与 $y$ 在母图中相邻。它们在四个独立集中的出现位置如下。],[Theorem　The vertices $x,y$ are adjacent in the ambient graph. Their membership patterns are as follows.])]
#tab((1fr,1fr,1fr,1fr,1fr),[ ],[$A$],[$B$],[$C$],[$D$],[$x$],[1],[0],[1],[0],[$y$],[0],[1],[0],[1])
#b([由 #prior("82")，$(A without B) inter (C without D)$ 恰有一点。它只能是 $x$，所以 $x$ 不在 $D$。反向同理，$y$ 不在 $A$。],[By #prior("82"), $(A without B) inter (C without D)$ has size one. Its only candidate is $x$, so $x$ is absent from $D$. Reversing the walk excludes $y$ from $A$.])

#b([同一反向论证把第 82 篇的 $z$ 确定为一。因此 $a=6+z=7$，消除了先前的另一个可能值。],[The same reversal fixes the variable $z$ of that paper at one. Thus $a=6+z=7$, removing the other possibility.])

#pagebreak()
#top([1],[从交数到邻接],[From counts to adjacency])
#b([以 $C$ 为基点，两紧邻集 $B,D$ 的删除部分恰好重合八点。这个交叠为],[Based at $C$, the deletion sets for its two tight neighbors $B,D$ overlap in exactly eight points. Their overlap is])

$ H=(C without B) inter (C without D). $
#b([因为 $y$ 在 $C$ 外，它有八个邻点在 $C$ 中。又因 $y$ 属于 $B,D$ 两个独立集，这八个邻点都不在 $B$ 或 $D$。所以上述包含关系必为等号。],[Since $y$ is outside $C$, it has eight neighbors in $C$. Since it belongs to both independent sets $B,D$, none of those neighbors belong to either set. The inclusion must therefore be equality.])

$ N(y) inter C=H. $
#b([第一部分已经得到 $x in H$，这就证明了指定的边。反过来，知道 $x$ 与 $y$ 相邻也可直接用独立性推出 $x$ 不在 $D$。],[The first part places $x$ in $H$, proving the specified adjacency. Conversely the edge itself would exclude $x$ from $D$ by independence.])

#sub([低度对照],[Smaller model])
#b([在 7 度霍夫曼–辛格尔顿图中，程序遍历 294,000 条三步不折返游走。恰有 126,000 条得到母图边。逐条都满足相邻当且仅当 $x$ 不在末项。],[The script visits 294,000 three-step walks without immediate reversal in the degree-seven Hoffman–Singleton model. Exactly 126,000 give an ambient edge. In every case adjacency is equivalent to absence of $x$ from the last set.])

#code("Trade.Three.far · Three.edge · Three.seven")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
