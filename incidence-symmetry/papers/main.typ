#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([五十条满基线迫使完全匹配分解],[Fifty full bases force perfect matchings])
  set document(title:if zh {"五十条满基线迫使完全匹配分解"} else {"Fifty full bases force perfect matchings"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 127 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 127]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([若至少五十条基线各有七个分支，则每个分支错排都是四个不交的二循环。每条满基线的七个分支因此分解了八点完全图的全部边。],[If at least fifty bases have seven arms, each arm permutation consists of four disjoint transpositions. The seven arms of any full base therefore partition the edges of the complete graph on eight points.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([至多一个例外点],[At most one exceptional point])

#b([称 $B$ 上一点为活跃点，若另有满基线经过它。未满基线总共至多七条。若一点不活跃，除 $B$ 外经过它的七条直线就用完了这个额度。],[Call a point of $B$ active if another full base passes through it. There are at most seven nonfull lines. An inactive point uses all seven through its pencil after removing $B$.])

#b([不同点对应的这两组七条线不相交，否则两点会确定第二条直线。因此每条基线上至多有一个不活跃点。],[For distinct points these two sets of seven lines are disjoint, since otherwise two points would determine a second line. Thus each base has at most one inactive point.])

#pagebreak()
#top([2],[从局部交换到完全匹配],[From local reversals to matchings])

#b([若 $f_A(q)=p$ 且两点活跃，分别取通过它们的其他满基线。三条线组成三角形。#prior("126") 的证明只需两个辅助基线满，因而给出 $f_A(p)=q$。],[If $f_A(q)=p$ with both points active, take another full base through each. The three lines form a triangle. The proof of #prior("126") needs fullness only on the two auxiliary bases, and gives $f_A(p)=q$.])

#b([长度至少三的循环含有两个相邻活跃点，与刚证明的反向映射矛盾。错排又无固定点，故只剩二循环。],[A cycle of length at least three has consecutive active points, contradicting reversal. Fixed points are excluded, so only two-cycles remain.])

#b([由 #prior("110")，不同分支在任何输入上输出不同。由此直接计数，七行各有四条边，合计 $7 dot 4=28$，恰好覆盖八点完全图。],[By #prior("110") different arms disagree at each input. Counting four disjoint edges per row gives $7 dot 4=28$, the entire complete graph. This last edge count is a corollary of the formal involution theorem.])

#sub([核验范围],[Verification scope])
#code("richPair127 · flip127 · involution127")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
