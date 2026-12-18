#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([五十六个八点块的唯一补块],[The unique missing block among 56 eight-point blocks])
  set document(title:if zh {"五十六个八点块的唯一补块"} else {"The unique missing block among 56 eight-point blocks"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XCVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 98 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 98]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，若 56 个紧邻集都删除基点集的同一点，则其邻域中的 56 个八点块有唯一的八点补块。该结论先在局部成立，补块能否对应完整独立集需要另外证明。],[Suppose 56 tight neighbors delete a common point in a hypothetical degree-57 Moore graph. The resulting 56 blocks of eight in its neighborhood have a unique completing eight-set. Extending this local block to a full independent set is a separate question.])

#sub([平方和排除未覆盖点],[A square sum excludes uncovered points])
#b([固定 400 点独立集 $C$ 和 $x in C$。族 $L$ 的成员都是从 $C$ 新增 57 点、删除 $x$ 的 400 点独立集。记 $t$ 为成员数，$m(y)$ 为包含 $y$ 的成员数。对 $y in N(x)$ 求和。],[Fix an independent 400-set $C$ and $x in C$. Members of $L$ are independent 400-sets adding 57 points relative to $C$ and omitting $x$. Write $t$ for their count and $m(y)$ for the number containing $y$. Sum over $N(x)$.])

$ sum_y m(y)=8t, quad sum_y m(y)^2=t(t+7). $
#b([第二式把每个点的次数分给包含它的每个块，再按块求和。由 #prior("97")，每块得到 $t+7$。],[For the second identity, credit each block containing a point with that point's multiplicity. By #prior("97") every block receives $t+7$.])

#boxy[#b([当 $t=56$ 时，所有 57 个点都出现七次或八次。],[When $t=56$, every one of the 57 points occurs seven or eight times.])]
#b([因为整数 $m$ 满足 $(m-7)(m-8)>=0$，而总和恰好为零。],[Indeed $(m-7)(m-8)>=0$ for integer $m$, while the sum is exactly zero.])

$ 56 dot 63-15 dot 448+56 dot 57=0. $
#pagebreak()
#top([1],[重建缺失的一块],[Reconstructing the missing block])
#b([令 $P$ 为次数恰好为七的点集。相对于每点八次，总缺额为 $8 dot 57-448=8$。每个缺额点恰缺一次，所以 $P$ 有八点。],[Let $P$ consist of the points of multiplicity seven. Relative to eight occurrences per point, the total deficit is $8 dot 57-448=8$. Each deficient point lacks exactly one occurrence, so $P$ has eight points.])

#b([每个已有块的次数和为 63，比 $8 dot 8$ 少一。因此 $P$ 与每一个已有块恰交于一点。若另一个八点集也与每块恰交一点，则它的次数和是 56，只能由八个七次点组成，故必等于 $P$。],[Each existing block has multiplicity sum 63, one below $8 dot 8$. Thus $P$ meets each existing block once. Any other eight-set meeting all blocks once would have sum 56. It could only consist of eight points of multiplicity seven and must equal $P$.])

#tab((2fr,1fr,1fr),[#b([次数],[Multiplicity])],[7],[8],[#b([点数],[Points])],[8],[49],[#b([每块点数],[Per block])],[1],[7])
#sub([复算与证明范围],[Verification scope])
#b([7 度模型中，程序依次移除七个三点块之一，由剩余次数恢复缺块，共检查 10,500 次。Lean 证明平方和、次数二值性、补块大小及其逐块交数。唯一性由上面的求和推出。],[In the degree-seven model the script removes each of seven triples in turn, recovering the missing block in 10,500 trials. Lean verifies the square sum, the two multiplicities, block size and intersections. Uniqueness follows by the sum argument above.])

#code("Trade.Family97.square98 · range98 · missing98")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
