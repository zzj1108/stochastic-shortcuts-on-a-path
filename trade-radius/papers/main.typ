#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([指定新增点的八次上限],[At most eight tight neighbors adding a prescribed point])
  set document(title:if zh {"指定新增点的八次上限"} else {"At most eight tight neighbors adding a prescribed point"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXXVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 87 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 87]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，固定一个 400 点独立集及其外部一点。所有新增该点的紧交换至多八次，这里按不同的目标独立集计数。],[Fix an independent 400-set and one exterior point in a hypothetical degree-57 Moore graph. At most eight distinct tight neighbors add this point.])

#sub([共同删去的点],[The common deletions])
#b([设基点为 $S$，指定 $x$ 不在 $S$。令 $P=N(x) inter S$，它有八点。紧邻集 $T$ 是另一个 400 点独立集，且 $T without S$ 恰有 57 点。只考虑包含 $x$ 的紧邻集。],[Let the base be $S$ and take $x$ outside it. Put $P=N(x) inter S$, of size eight. A tight neighbor $T$ is another independent 400-set with 57 points in $T without S$. Restrict attention to neighbors containing $x$.])

#boxy[#b([任取两个这样的不同紧邻集 $T,U$，它们共同删除的点恰为 $P$。],[For two distinct such neighbors $T,U$, the common deletions are precisely $P$.])]
$ (S without T) inter (S without U)=P. $
#b([独立性给出从右到左的包含。由 #prior("74")，$U$ 保留了 $S without T$ 中的 49 点。因此左侧恰有 $57-49=8$ 点，证明等号。],[Independence gives inclusion from right to left. By #prior("74"), $U$ retains 49 points of $S without T$. The left side has size $57-49=8$, proving equality.])

#note(b([共同删除的位置完全由母图的邻接关系决定，和选取哪两个紧邻集无关。],[The common deletions depend only on ambient adjacency, independently of the pair chosen.]))
#pagebreak()
#top([1],[互不相交的剩余部分],[Disjoint remainders])
#b([对每一个符合要求的 $T$，把公共的八点从删除集中取走。余下各集有 49 点，两两不交，都包含在 $S without P$ 中。],[For each eligible $T$, remove the common eight points from its deletion set. The remaining sets have size 49, are pairwise disjoint and lie in $S without P$.])

$ Q_T=(S without T) without P, quad Q_T inter Q_U=emptyset quad (T!=U). $
#b([若有 $t$ 个这样的紧邻集，计算并集大小可得],[For $t$ such neighbors the size of their union gives])

$ 49t<=400-8=392, quad t<=8. $
#b([若有八个，剩余部分就分割全部 392 个点。这只是取等的必要结构。若把所有外部点的界加起来，每个紧邻集会被计数 57 次，故得到 $57t_"all"<=2850 dot 8$，与 #prior("80") 的 400 上界一致。],[At equality the remainders partition all 392 points. This is a necessary structure for equality. Summing over outside points counts each neighbor 57 times, giving $57t_"all"<=2850 dot 8$, consistent with the bound of 400 in #prior("80").])

#sub([低度对照],[Lower-degree comparison])
#b([程序在 7 度图中遍历 3500 个基点和外点的组合。每组都有三个紧邻集新增指定点，三个四点余集恰好分割十二点。],[The degree-seven check covers 3500 pairs of a base and exterior point. Each has three tight neighbors adding that point, with three four-point remainders partitioning twelve points.])

#tab((1fr,1fr,1fr,1fr),[#b([度],[Degree])],[$P$],[$Q_T$],[#b([上限],[Bound])],[7],[3],[4],[3],[57],[8],[49],[8])
#code("Trade.shared87 · eight87")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
