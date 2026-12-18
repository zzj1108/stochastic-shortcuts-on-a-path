#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([紧交换森林的 457 上界与中心度数缺口],[A 457 bound and a gap in central degrees])
  set document(title:if zh {"紧交换森林的 457 上界与中心度数缺口"} else {"A 457 bound and a gap in central degrees"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([C  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 100 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 100]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，以 400 点独立集为顶点，每次交换 57 点时连边。每个连通分量至多含 457 个独立集。超过 441 个成员时，分量中必有度数为 57 的顶点。],[Join independent 400-sets of a hypothetical degree-57 Moore graph when one replaces 57 points of the other. Every component contains at most 457 sets. A component larger than 441 must have a vertex of degree 57.])

#sub([分量定理],[Component theorem])
#b([下文度数指紧交换图中的邻集数。母图的顶点数为 3250。紧交换图的分量是可经紧交换相互到达的独立集族，对取紧邻集封闭。],[Degree below counts neighbors in the tight exchange graph. The ambient graph has 3250 vertices. A component is a family of mutually reachable sets closed under taking tight neighbors.])

#boxy[#b([第 90 篇的 763 上界降至 457。若不存在度数为 57 的顶点，上界进一步降至 441。],[The bound of 763 in Paper 90 drops to 457. In the absence of a degree-57 vertex it drops further to 441.])]
#b([由 #prior("79") 和 #prior("86")，紧交换图是直径至多四的树的并。由 #prior("90")，每个非空分量都有一个中心 $C$，所有成员在两步内可达。],[By #prior("79") and #prior("86") the exchange graph is a forest of trees of diameter at most four. By #prior("90") each nonempty component has a center $C$ reaching all its members within two steps.])

#b([记中心度数为 $t$，能从中心继续向外走第二步的方向数为 $k$。当 $k>0$ 时，下面的限制是两个上界的关键。],[Let $t$ be the central degree and $k$ the number of directions admitting a second outward step. For $k>0$ the following restriction is key to both bounds.])

$ t in {1,2,dots,55,57}. $
#b([列出的数是必要范围。没有断言每个值都可实现。],[These are necessary candidates only. Attainment is not asserted.])

#pagebreak()
#top([1],[为什么跳过 56],[Why 56 is skipped])
#b([若 $k>0$，取一条从中心开始的两步不立即折返游走。由 #prior("95")，存在 $x in C$ 被每个紧邻集删除。因此 $t<=57$。这一步适用于所有方向，包括不能再延伸的方向。],[If $k>0$, choose two steps from the center without immediate reversal. By #prior("95") there is a point $x in C$ omitted by every neighbor. Thus $t<=57$. This applies even to directions with no further step.])

#b([若 $t=56$，对中心的完整邻集族应用 #prior("99")。它产生新的 400 点独立集，与 $C$ 相距一次紧交换。因为分量对取邻集封闭，这个集合既必须已列入又必须是新的，矛盾。],[If $t=56$, apply #prior("99") to the full neighborhood. It produces a new independent 400-set one tight step from $C$. Closure requires this new set to be already listed, a contradiction.])

#sub([每个方向的第二层大小],[Second-layer counts by direction])
#b([当 $t>=9$ 时，由 #prior("96")，中心的每个邻集度数至多八。扣除返回中心的一条边，每个方向至多贡献七个第二层成员。],[If $t>=9$, every neighbor has degree at most eight by #prior("96"). Removing the return edge leaves at most seven members of the second layer per direction.])

#b([当 $k>=2$ 时也有同样的七点界。对每个能延伸的方向，另选一个可延伸方向，就能应用 #prior("88") 的四步路径论证。这一情况不要求中心度数很高。],[The same seven-member bound holds for $k>=2$. Each extending direction has a second one as a witness for the four-step argument of #prior("88"). This case needs no high central degree.])

#b([因此只要以上任一条件成立，便有],[Whenever either condition applies we have])

$ op("card")(M)<=1+t+7k<=1+8t. $
#pagebreak()
#top([2],[边界情形与最终计数],[Boundary cases and final count])
#b([若 $k=0$，整个分量只含中心及其邻集。用 #prior("80") 的一般度数上界得 401。若 $k=1$ 且 $t<=8$，唯一可延伸的邻集至多有 399 个向外选择，合计至多 408。],[When $k=0$ only the center and its neighbors occur. The general degree bound of #prior("80") gives 401. If $k=1$ and $t<=8$, the unique extending neighbor has at most 399 outward choices, giving at most 408.])

#tab((2fr,1.6fr,1fr),[#b([情形],[Case])],[#b([计算],[Count])],[#b([上界],[Cap])],[$k=0$],[$1+400$],[401],[$k=1,t<=8$],[$1+8+399$],[408],[#b([其余且],[Other with]) $t<=55$],[$1+8 dot 55$],[441],[$k>0,t=57$],[$1+8 dot 57$],[457])
#b([所以超过 441 时所选中心必须有 57 个邻集。若达到 457，每个方向都必须有七个不同的向外选择，第二层恰有 399 个成员。这给出了检验取等构型的一项必要条件。],[Above 441 the chosen center must have 57 neighbors. At 457 every direction must supply seven distinct outward choices, with 399 members in the second layer. This gives a necessary test for equality.])

#sub([形式化范围],[Formal scope])
#b([Lean 验证度数缺口、分层计数、分量上界及超过 441 的必要条件。程序枚举放宽的层数约束。它没有构造达到上界的图。四步路径的可达性和母图的存在性仍未解决。],[Lean checks the degree gap, layer counts, component bound and the necessary condition above 441. The program enumerates relaxed constraints without constructing an extremizer. Attainment of four steps and existence of the ambient graph remain open.])

#code("Trade.gap100 · layers100 · radius100 · component100")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
