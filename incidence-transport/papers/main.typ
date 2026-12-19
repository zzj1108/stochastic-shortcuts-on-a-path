#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([满三角形强制的二循环],[Two-cycles forced by a full triangle])
  set document(title:if zh {"满三角形强制的二循环"} else {"Two-cycles forced by a full triangle"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 126 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 126]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([若三条满基线构成三角形，每条边上将一个端点送往另一个端点的分支必须交换这两个端点。],[On a triangle of full bases, an arm sending one endpoint of a side to the other must interchange the two endpoints.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([共同输入],[A common input])

#b([令 $B,H$ 交于 $q$，横截线 $E$ 在两线上截得 $p,j$。三个顶点各不相同。每条满基线有七个分支。由 #prior("115") 可取],[Let $B,H$ meet at $q$ and let $E$ cut them at $p,j$. The three vertices are distinct. Each full base has seven arms. By #prior("115") choose])

$ f_A(q)=p, quad f_K(q)=j. $

#b([记 $i,z$ 为两个分支对 $q$ 的逆像。这两个点分别在 $B,H$ 上且都不是 $q$，因此确定一条直线 $J$。],[Let $i,z$ be the inverse images of $q$ in these arms. They lie on $B,H$ respectively and neither equals $q$. Thus they determine a line $J$.])

#pagebreak()
#top([2],[让投影中心移动],[Varying the projection center])

#b([对 $E$ 上异于两端点的任意一点 $v$，选一条把 $v$ 送到 $p$ 的分支。允许这个辅助分支随 $v$ 改变。两条原始分支保持固定。],[For any point $v$ of $E$ other than the endpoints, choose an arm sending $v$ to $p$. This auxiliary arm can vary with $v$. The original two arms remain fixed.])

#b([以经过 $q,v$ 的直线作为 #prior("125") 的输入线。两个输入都等于 $q$，故该定理给出 $v in J$。于是],[Use the line through $q,v$ as the input line of #prior("125"). Both inputs equal $q$, so that theorem gives $v in J$. Hence])

$ E without {p,j} subset.eq J. $

#b([左侧有六点，而两条不同直线只能共享一点。因此 $J=E$，进而 $i=p$，即 $f_A(p)=q$。交换两条基线的角色给出另一侧结论。],[The left side contains six points while distinct lines share only one. Thus $J=E$ and $i=p$, giving $f_A(p)=q$. Interchanging the roles gives the other side.])

#sub([核验范围],[Verification scope])
#code("reverse126")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
