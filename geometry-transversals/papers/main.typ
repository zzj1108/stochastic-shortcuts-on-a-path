#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([从两点封闭性重建唯一紧交换],[A unique tight exchange from pair closure])
  set document(title:if zh {"从两点封闭性重建唯一紧交换"} else {"A unique tight exchange from pair closure"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 164 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 164]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([固定一个 400 点独立集 C，线为外部点在 C 内的邻点集。候选平面 P 为 C 中 57 个点，包含其中任意两点确定的整条线。令 R 收集完全落在 P 中的线的外部标签。],[Fix an independent 400-set C. Lines are the neighbor sets in C of exterior vertices. A candidate plane P consists of 57 points of C containing every line determined by two of its points. Let R collect the exterior labels of lines contained in P.])
#sub([主要结论],[Result])
#b([这样的 P 恰为某个紧交换的删点集，且交换结果唯一。这里的充分性将仅涉及中心点线关系的封闭检验转化成原图上的构造。],[Such a P is precisely the deletion set of a tight exchange, with unique result. Sufficiency turns a closure test involving only incidence at the center into a construction in the original graph.])
#boxy(align(center,[$ B = (C without P) union R $]))
#note(b([前置结果],[Background]) + [  ] + prior("161") + [ · ] + prior("162") + [ · ] + prior("163"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([由第 163 篇，R 中两个不同标签在 P 内有共同邻点。三角形禁令排除两标签相邻，公共邻点唯一性排除它们再有外部公共邻点。因此各标签在外部诱导图中的闭邻域互不相交。它们在 C 内的邻点并集恰为 P，因为每个平面点都在八条内线上。],[By Paper 163 distinct labels in R have a common neighbor in P. Triangle exclusion forbids adjacency, and uniqueness forbids another common neighbor outside C. Their closed neighborhoods in the exterior graph are disjoint. Their neighbors inside C cover precisely P since every plane point lies on eight internal lines.])
#boxy(align(center,[$ abs(B) = 400 - 57 + 57 = 400 $]))
#b([因此加入 R 不会产生内部边或通向保留点的边。第 162 篇保证成员数正确。反向及唯一性由第 161 篇给出，因为属于 R 的标签恰是必须加入的全部外部点。复算仅检验抽象模型的关联部分。],[Adding R creates no internal edge or edge to a retained point. Paper 162 gives the required size. Paper 161 supplies necessity and uniqueness since R consists exactly of the additions. The model check concerns incidence only.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([TransversalsMain.lean]). #b([关键定理],[Key declarations]) #code([build164]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
