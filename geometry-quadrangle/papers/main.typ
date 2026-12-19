#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([闭集上的透视对应与内线相交],[Perspectivity and intersecting lines in a closed set])
  set document(title:if zh {"闭集上的透视对应与内线相交"} else {"Perspectivity and intersecting lines in a closed set"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 163 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 163]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在第 162 篇的 57 点闭集 P 中取一条内线 Z 及其外一点 x。把 Z 的每个点 u 映到连接 x 和 u 的线。目标为过 x 且包含在 P 中的线束。],[In a closed 57-set P as in Paper 162 take an internal line Z and a point x in P off Z. Send each point u of Z to the line joining x and u. The target is the pencil of internal lines through x.])
#sub([主要结论],[Result])
#b([该对应是八个点与八条线之间的双射。因而闭集中任意两条不同内线恰交一点。证明只用原图的唯一公共邻点规则与封闭性。],[The correspondence is a bijection between eight points and eight lines. Thus two distinct internal lines in a closed set meet exactly once. The argument uses closure and uniqueness of common neighbors in the original graph.])
#boxy(align(center,[$ abs(P without {x}) = 56 = 8 times 7 $]))
#note(b([前置结果],[Background]) + [  ] + prior("161") + [ · ] + prior("162"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([由封闭性，每条连接线都在 P 内。过 x 的每条内线容纳其余七点，这些七点组无交并覆盖其余 56 点，因此目标线束大小为八。若两个不同的 u 给出同一条线，它就和 Z 共有两点，只能等于 Z，与 x 不在 Z 上矛盾。],[Closure keeps each joining line inside P. The internal lines through x partition the remaining 56 points into sevens, giving eight targets. If two different points u gave the same line, that line would share two points with Z and hence equal Z, contradicting the choice of x.])
#boxy(align(center,[$ 8 = abs(Z) = abs({L subset.eq P : x in L}) $]))
#b([单射遂为满射。对另一条内线任选其上一点 x，若它在 Z 上已得到交点，否则由满射性得到交点。唯一性来自两条不同的线不能共享两点。程序遍历抽象平面中全部非关联点线对。],[The injection is onto. Choose x on another internal line. If x lies on Z we are done, and otherwise surjectivity produces an intersection. Distinct lines cannot share two points. The check traverses every nonincident point-line pair in the model plane.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([QuadrangleMain.lean]). #b([关键定理],[Key declarations]) #code([pencil163, meet163]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
