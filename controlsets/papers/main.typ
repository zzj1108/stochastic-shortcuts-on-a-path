#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([紧交换图中的距离转移表],[Distance transitions along tight exchanges])
  set document(title:if zh {"紧交换图中的距离转移表"} else {"Distance transitions along tight exchanges"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 78 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 78]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([假定存在 57 度摩尔图。固定一个 400 点独立集作为参照，连续作 57 点紧交换时，新增点数只能在六个数值之间逐级移动。],[Assume a degree-57 Moore graph exists. Starting at a fixed independent 400-set, successive tight exchanges of 57 points can move the number of additions relative to the start only between consecutive entries of a six-value list.])

#sub([以参照集为基准],[Distances from a reference set])
#b([固定 $R$，沿紧边从 $S$ 走到 $T$。令 $n=d(S,R)$，$m=d(T,R)$，距离为两集合之差中单侧的点数。记 $c,p$ 为 $R$ 在 $T without S$ 及 $S without T$ 中的点数。],[Fix $R$ and move along a tight edge from $S$ to $T$. Write $n=d(S,R)$ and $m=d(T,R)$, counting the one-sided difference. Let $c,p$ count points of $R$ in $T without S$ and $S without T$ respectively.])

#boxy[#b([每个从 $R$ 出发的游走都遵循下表。每格写成 $(m,c,p)$，横线表示没有该方向的转移。],[Every walk from $R$ obeys the table. Entries give $(m,c,p)$. A dash means that direction is impossible.])]
#tab((1fr,2fr,2fr),[$n$],[#b([靠近],[Inward])],[#b([远离],[Outward])],[0],[–],[(57, 0, 57)],[57],[(0, 57, 0)],[(105, 1, 49)],[105],[(57, 49, 1)],[(147, 1, 43)],[147],[(105, 43, 1)],[(180, 3, 36)],[180],[(147, 36, 3)],[(207, 4, 31)],[207],[(180, 31, 4)],[–])
#b([这是必要条件表，并未构造每种转移。即使走过多条边，两个可达集合也至少共有 $400-207=193$ 个点。],[These are necessary conditions. No transition is asserted to occur. Any two connected sets share at least $400-207=193$ points however long the walk.])

#pagebreak()
#top([1],[有限排除证书],[A finite elimination certificate])
#b([首行来自定义，第二行由返回原点或 #prior("74") 的两紧邻集公式给出。其余各行使用同一篇的三集公式。],[The first row is immediate. The second follows by returning to the base or using the distinct-neighbor formula of #prior("74"). In all later rows its triple census gives])

$ n=8l+c, quad p=57-l-c, quad m=8l+p. $
#b([给定 $n$，只需检查 $0<=c<=57$，其中 $n-c$ 为非负的八的倍数且 $p>=0$。用 #prior("77") 的整数矩界逐项筛去不合格的 $c$。下表每项是被排除的 $c$ 和一个证明它不可能的 $k$。],[Given $n$, retain $0<=c<=57$ with $n-c$ a nonnegative multiple of eight and $p>=0$. Apply the integer moment test of #prior("77"). Each pair below gives a rejected $c$ and a witnessing $k$.])

$ 16k c > c(c-1)+k(k+1)(57-p). $
#tab((1fr,5fr),[$n$],[$(c,k)$],[105],[(9,1)　(17,2)　(25,3)　(33,3)　(41,4)],[147],[(11,1)　(19,2)　(27,3)　(35,4)],[180],[(12,2)　(20,2)　(28,3)],[207],[(7,1)　(15,2)　(23,3)])
#b([每个剩余项的 $m$ 都回到第一页的数列，因此由游走长度归纳即可。末行尤其依赖整数修正，因为 $c=7$ 会允许下一步达到 225。],[Each surviving $m$ is again on the list, so induction on walk length suffices. The final row needs the integer correction since $c=7$ would allow a step to 225.])

#note(b([Lean 核验后四行。程序独立遍历所有非负交数组合，并另算 7 度图中的实际转移。],[Lean checks the last four rows. The script enumerates count pairs independently and also computes observed transitions at degree seven.]))
#code("Trade.row105 · row147 · row180 · row207")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
