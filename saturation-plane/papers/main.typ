#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([饱和紧交换族中的七阶射影平面],[A plane of order seven from saturated exchanges])
  set document(title:if zh {"饱和紧交换族中的七阶射影平面"} else {"A plane of order seven from saturated exchanges"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 101 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 101]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(15.4pt,15pt))
#set par(leading:b(1.16em,0.91em))
  #sub([摘要],[Abstract])
#b([若同一 400 点独立集有 57 个紧邻集同时删去一点，则该点的邻域承载一个七阶射影平面。],[If 57 tight neighbors of an independent 400-set delete the same point, its neighborhood carries a projective plane of order seven.])

#sub([从交换到关联],[From exchanges to incidence])

#b([设有限简单图每点度数为 57，相邻点没有公共邻点，不相邻的不同点恰有一个公共邻点。取独立集 $C$，大小为 400。称另一个同样大小的独立集 $B$ 为紧邻集，若它恰好替换 57 点。],[Work in a finite simple 57-regular graph. Adjacent vertices have no common neighbor and distinct nonadjacent vertices have exactly one. Fix an independent 400-set $C$. A tight neighbor $B$ is an independent 400-set replacing exactly 57 points.])

#b([固定 $x in C$，取 57 个都不含 $x$ 的紧邻集组成族 $L$。令 $P=N(x)$，把每个成员在 $P$ 上的迹作为直线。由 #prior("97") 的交点公式和 #prior("84") 的单点定理，两条不同直线恰交于一点。],[Take a family $L$ of 57 tight neighbors omitting $x in C$. On $P=N(x)$ take their traces as lines. The intersection formula of #prior("97") and the singleton theorem of #prior("84") give exactly one point on any two distinct lines.])

$ ell_B = P inter B, quad abs(ell_B) = 8. $

#b([每个外点恰邻接独立集的八点，故上式成立。重点是反向证明两点也确定唯一直线。],[The size follows from the eight neighbors of an outside vertex in a 400-set. The converse incidence axiom requires a separate count.])

#pagebreak()
#top([2],[两点定线],[Joining two points])

#b([记 $m(y)$ 为过点 $y$ 的直线数。由 #prior("97")，各项至多为 8。按直线求和给出],[Write $m(y)$ for the number of lines through $y$. Each is at most eight by #prior("97"). Counting first by lines gives])

$ sum_(y in P) m(y) = 57 dot 8 = 8 abs(P). $

#b([故每一点均达到上界。固定一点，从过它的八条直线中删去此点，余下八个七元集两两不交，否则两条线有两个交点。其并含 56 点，恰好覆盖其余各点。],[Each point therefore attains the cap. Fix one point and remove it from its eight lines. The eight remainders of size seven are disjoint, since an overlap would give two intersections. Their 56 points exhaust all other points.])

#b([取一条线上的两点及线外一点。三条连线总共至多含 24 点，故能再取一点避开三线。这给出无三点共线的四点，排除了退化情形。存在性仍取决于假设。],[Take two points on a line and a third outside it. Their three joining lines cover at most 24 points. A fourth point outside this union gives a quadrangle. This last nondegeneracy observation is a written corollary. Existence of the configuration remains conditional.])

#sub([核验范围],[Verification scope])
#code("pencil101 · meet101 · plane101")

#note(b([Lean 4.19 核验上述条件定理。Python 穷举霍夫曼–辛格尔顿图中的 1,500 组小参数类比，仅作交叉检查。],[Lean 4.19 checks the conditional results above. Python independently tests 1,500 smaller configurations in the Hoffman–Singleton graph as a cross-check.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
