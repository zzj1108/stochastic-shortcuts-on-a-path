#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([外部顶点的八类邻点定位],[Locating the eight classes met by an exterior vertex])
  set document(title:if zh {"外部顶点的八类邻点定位"} else {"Locating the eight classes met by an exterior vertex"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXLII  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 19 日],[WORKING MANUSCRIPT   /   19 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(12.6pt,13.1pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(0.80em,0.63em),justify:true,spacing:0.86em)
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
  #sans(b([组合数学  /  网络优化   ·   第 142 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 142]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([沿用第 141 篇的 400 点独立集 C、共同删点 x 与紧邻集族 L。把 C 中除 x 外的点按通往 x 的唯一路径中点分为 57 个七点类。取既不在 C 中也不邻接 x 的顶点 z。记录 z 的邻点在 C 中命中的类，得到局部点集 S。],[Use the independent 400-set C, common deletion x and tight family L of Paper 141. Partition C minus x into 57 classes of size seven by the midpoint of the unique path to x. For z outside C and outside the neighborhood of x, let S record the classes containing its neighbors in C.])
#sub([主要结论],[Result])
#b([每个这样的 S 恰有八点。如果 z 不属于任何旧紧邻集，且 S 含有重数七的点 y，那么 S 就是 y 确定的候选缺线。],[Each such S has eight points. If z is outside every old tight neighbor and S contains a point y of multiplicity seven, then S is precisely the candidate missing line at y.])
#boxy(align(center,[$ |S| = |N(z) inter C| = 8 $]))
#note(b([前置结果],[Background]) + [  ] + prior("81") + [ · ] + prior("103") + [ · ] + prior("141"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([由 400 点独立集的等号性质，z 在 C 中恰有八个邻点。这些邻点不可能有两个属于同一类，否则 z 和该类的标号点有两个公共邻点。标号点与 z 不同，因为 z 不邻接 x。],[The equality law for independent 400-sets gives eight neighbors of z in C. Two cannot belong to the same class. Otherwise z and the class label would have two common neighbors. They are distinct because z is outside the neighborhood of x.])
#boxy(align(center,[$ y in S quad ==> quad S ⊆ P_y quad "when z is uncovered" $]))
#b([若 S 的两个不同标号同在一条旧线上，则对应的两个 C 中邻点都被该次交换删除。第 81 篇的强制闭包把它们的公共邻点 z 放入旧紧邻集。因此未覆盖时，S 中所有其他标号都不与 y 共线。由第 141 篇，两边同为八点，包含即相等。],[If two labels in S are on one old line, both corresponding neighbors in C are removed by that exchange. Forced closure from Paper 81 puts their common neighbor z in the old tight set. For uncovered z every other label in S thus avoids old lines through y. Paper 141 gives equal sizes, so inclusion is equality.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([FootprintMain.lean]). #b([关键定理],[Key declarations]) #code([shadowSize142, capture142, locate142]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
