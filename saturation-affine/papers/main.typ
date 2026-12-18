#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([线外七元类中的唯一标记],[A unique mark in each off-line group])
  set document(title:if zh {"线外七元类中的唯一标记"} else {"A unique mark in each off-line group"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 108 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 108]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(15.4pt,15pt))
#set par(leading:b(1.16em,0.91em))
  #sub([摘要],[Abstract])
#b([第二次交换在基线外的每个七元类中恰删一点。所有经过该类标号的直线，其选点都与同一个删点相邻。],[The second exchange deletes one point in every group off the base line. All selections on lines through the group label see that same deleted point.])

#sub([构型与记号],[Configuration])

#b([设有限简单图每点度数为 57，相邻点无公共邻点，不同非邻点有唯一公共邻点。取 400 点独立集 $C$ 和 $x in C$。族 $L$ 含 57 个不含 $x$ 的 400 点独立集，每个都替换 $C$ 的 57 点，称为紧邻集。],[In a finite simple 57-regular graph, adjacent vertices have no common neighbor and distinct nonadjacent vertices have one. Fix an independent 400-set $C$ and $x in C$. Let $L$ consist of 57 independent 400-sets omitting $x$, each replacing 57 points of $C$. We call such exchanges tight.])

#b([由 #prior("101")，$P=N(x)$ 上的迹 $ell_B=P inter B$ 构成七阶射影平面。下文用成员名指代对应直线。],[By #prior("101"), the traces $ell_B=P inter B$ on $P=N(x)$ form a plane of order seven. We also refer to a line by the name of its member.])

#b([取 $B in L$。再做一次紧交换，到达含 $x$ 的独立集 $A != C$。记 $F_D=D without (C union P)$。],[Fix $B in L$ and make a second tight exchange to an independent set $A != C$ containing $x$. Write $F_D=D without (C union P)$.])

#sub([线外的类],[Groups off the line])

#b([取 $y in P without ell_B$。由 #prior("103")，下式中的七元类全部保留在 $B$ 中。我们要证明它只损失一个成员。],[Take $y in P without ell_B$. By #prior("103"), the group below survives intact in $B$. We show it loses exactly one member.])

$ K_y = (N(y) inter C) without {x}, quad abs(K_y without A) = 1. $

#pagebreak()
#top([2],[存在、唯一与一致性],[Existence, uniqueness and agreement])

#b([任取经过 $y$ 的线 $D$。它与 $B$ 不同。由 #prior("107")，有唯一选点 $w_D in A inter F_D$。横截设计定理（#prior("105")）给出与它相邻的唯一组员 $u in K_y$。由于 $A$ 独立，$u$ 必被删去。],[Choose a line $D$ through $y$. It differs from $B$. By #prior("107") there is a unique selection $w_D in A inter F_D$. The transversal property of #prior("105") supplies its unique neighbor $u in K_y$. Independence of $A$ forces the deletion of $u$.])

#b([假设两个不同组员都被删去。逆交换从 $A$ 到 $B$ 时，它们同为新增点。由 #prior("81")，其公共邻点 $y$ 属于 $A$。但 $x$ 也属于 $A$ 且与 $y$ 相邻，矛盾。],[Suppose two group members were removed. Both are added in the reverse exchange from $A$ to $B$. By #prior("81") their common neighbor $y$ belongs to $A$. This contradicts adjacency to $x$, which is already in $A$.])

#b([故无论如何选取过点线，所得组员都相同。平面中共有 49 个线外点，因而得到 49 个分属不同组的标记。],[The marked group member is therefore independent of the chosen line through the label. The 49 off-line labels yield 49 marks in distinct groups.])

#sub([核验范围],[Verification scope])
#code("mark108 · align108")

#note(b([Lean 4.19 核验上述条件定理。Python 穷举霍夫曼–辛格尔顿图中的 1,500 组小参数类比，仅作交叉检查。],[Lean 4.19 checks the conditional results above. Python independently tests 1,500 smaller configurations in the Hoffman–Singleton graph as a cross-check.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
