#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([六分支缺口与五十条满基线阈值],[The six-arm gap and a threshold of fifty full bases])
  set document(title:if zh {"六分支缺口与五十条满基线阈值"} else {"The six-arm gap and a threshold of fifty full bases"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 19 日],[WORKING MANUSCRIPT   /   19 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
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
  #sans(b([组合数学  /  网络优化   ·   第 124 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 124]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([不需要坐标，六个恢复共同删点的分支就能补到七个。若饱和的两层计数超过 441，则 57 条基线中至少有 50 条满基线。],[Without coordinates, six arms restoring a common deletion extend to seven. A saturated two-layer count above 441 requires at least 50 full bases among the 57.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([补全第七个分支],[Completing the seventh arm])

#b([设 $B$ 已有六个分支。将中心 $C$ 加入这六行，得到 $B$ 的七个不同紧邻集，均含有外点 $x$。按 #prior("123")，可补出不同于已知七行的第八行。],[Suppose $B$ has six arms. Adjoining the center $C$ gives seven distinct tight neighbors of $B$ containing its exterior point $x$. By #prior("123") an eighth row exists outside the seven.])

#b([新行不同于中心，故是第七个分支。这里的结论是存在补全，任意截取的子族仍可只有六行。],[The new row differs from the center and gives a seventh arm. This is an extension theorem. A chosen subfamily may still contain only six.])

#pagebreak()
#top([2],[第二层预算],[Counting the second layer])

#b([令 $F$ 为有七个分支的基线数。由 #prior("96")，每条基线至多有七个分支。未满基线现在至多有五个。由 #prior("120") 的共同删点恢复定理，第二层确实都由这种分支组成。],[Let $F$ count bases admitting seven arms. By #prior("96") no base has more than seven. An unfilled base now has at most five. The recovery theorem in #prior("120") ensures that these arms cover the second layer.])

#b([用并集上界，计入中心、第一层及第二层，得到],[Using the union bound and including the center and first layer gives])

$ 1+57+7F+5(57-F)=343+2F. $

#b([若 $F <= 49$，上界至多为 441。因此超过 441 时，未满基线至多七条。这个推论只用整数计数，尚未排除五十条满基线。],[For $F <= 49$ the bound is at most 441. A larger count leaves at most seven unfilled bases. This numerical consequence alone does not rule out fifty full bases.])

#sub([核验范围],[Verification scope])
#code("gap124 · budget124")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
