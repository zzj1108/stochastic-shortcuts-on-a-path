#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([由外部点的投影重建饱和星心],[Reconstructing a saturated hub from exterior projections])
  set document(title:if zh {"由外部点的投影重建饱和星心"} else {"Reconstructing a saturated hub from exterior projections"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 155 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 155]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([固定独立集 C 及其中一点 x。用 x 的 57 个邻点作为标签，按与 x 的公共邻点将其余 399 点分为 57 类。每个不邻接 x 的外部点，投影到它在 C 内的邻点所触及的八个类。记投影恰为 P 的外部点集为 Q(P)。],[Fix x in the independent 400-set C. Label the other 399 points by their common neighbors with x, giving 57 classes. Project each exterior vertex outside the neighborhood of x to the eight classes met by its neighbors in C. Write Q(P) for the fiber over P.])
#sub([主要结论],[Result])
#b([C 有 400 个紧邻集，当且仅当对每个 x 和每对不同标签，都有包含这一对的八元组 P 满足下式。检验只用原图与 C。尚不知道有没有满足检验的实例。],[C has 400 tight neighbors exactly when, for every x and every distinct pair of labels, some eight-set P containing that pair satisfies the test below. Only the original graph and C enter the test. Existence of a passing instance is open.])
#boxy(align(center,[$ abs(Q(P)) = 49 $]))
#note(b([前置结果],[Background]) + [  ] + prior("102") + [ · ] + prior("141") + [ · ] + prior("142") + [ · ] + prior("146") + [ · ] + prior("154"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([若已饱和，第 154 篇给出覆盖指定标签对的邻集 B。取 B 的八个局部标签为 P。B 在其余外部点中所加的每一点，因独立性只能触及 P 的类，由投影大小知恰好触及全部八类。反之投影为 P 的点由第 142 篇的双标签判据被 B 捕获。故 Q(P) 正是剩余的 49 点。],[At saturation Paper 154 supplies a neighbor B covering the pair. Let P be its eight local labels. Independence confines the projections of its remaining additions to P, hence they equal P by size. Conversely two labels force capture by B via Paper 142. Thus Q(P) consists of exactly the 49 remaining additions.])
#boxy(align(center,[$ 1 + 7 r = 57, quad 57 d = 2850 times 8 $]))
#b([反向用第 146 篇从每个合格投影构造紧邻集。于是每个标签都与其他 56 个标签配对，经过它的块数 r 为八。每个外部点均有 C 中的邻点，选其为 x 就得到该外部点的总负载也是八。对所有外部点计数得到紧邻集数 d 为 400。],[Conversely Paper 146 constructs a tight neighbor from each qualifying fiber. Every label pairs with all 56 others, so the number r of blocks through it is eight. Every exterior vertex has a neighbor x in C. At this x its local multiplicity equals its entire load. Summing these loads gives tight degree d equal to 400.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([SpreadsMain.lean]). #b([关键定理],[Key declarations]) #code([pool155, criterion155]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
