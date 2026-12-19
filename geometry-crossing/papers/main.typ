#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([封闭的 57 点集自动满足截面律],[Closed sets of 57 points satisfy the section law])
  set document(title:if zh {"封闭的 57 点集自动满足截面律"} else {"Closed sets of 57 points satisfy the section law"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 162 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 162]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([沿用第 161 篇的线。取 C 中 57 点组成的集合 P，只要求两点所确定的线全在 P 中。称这类集合为闭集。令 R 为包含在 P 中的线的标签集。这里没有预先指定交换邻集。],[Use the lines of Paper 161. Let P consist of 57 points of C and require only that the line determined by any two of them stays in P. Call P closed and write R for the labels of its contained lines. No exchange neighbor is given.])
#sub([主要结论],[Result])
#b([每个紧交换的删点集封闭。反过来，每个这样的闭集包含 57 条线，所有其余线恰交它一点。由此排除与闭集不相交的外部线。],[Every tight deletion is closed. Conversely every such closed set contains 57 lines, and all other lines meet it exactly once. In particular no exterior line avoids the closed set.])
#boxy(align(center,[$ abs(R) = (57 times 56)/(8 times 7) = 57 $]))
#note(b([前置结果],[Background]) + [  ] + prior("161"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([正向用第 161 篇。反向固定 P 中一点，其余 56 点按过该点的线分组。每组有七点，故该点在八条内线上。对点线关联作两次计数，得内线数为 57。],[The forward direction uses Paper 161. Conversely fix a point of P. Lines through it partition the other 56 points into classes of seven. Thus it lies on eight internal lines. Counting incidences gives 57 internal lines.])
#boxy(align(center,[$ 57 times 57 - 57 times 8 = 2793 = 2850 - 57 $]))
#b([每个点在全图有 57 个标签。扣掉内线贡献，剩余关联总数恰好等于外线数。封闭性限制每条外线至多贡献一，因而逐条取等。附带程序只检验抽象射影空间中的计数。],[Each point has 57 labels in the full graph. After removing the internal incidences the remaining total equals the number of external lines. Closure caps each contribution at one, forcing equality everywhere. The program checks counts in an abstract projective space only.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([CrossingMain.lean]). #b([关键定理],[Key declarations]) #code([flat162, count162]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
