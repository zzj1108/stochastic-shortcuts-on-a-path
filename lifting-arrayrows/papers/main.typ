#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([八类横截中的均匀出现次数],[Uniform frequencies across eight classes])
  set document(title:if zh {"八类横截中的均匀出现次数"} else {"Uniform frequencies across eight classes"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXLIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 144 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 144]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([设 C 是假设的 57 度摩尔图中的 400 点独立集。按第 103 篇将除 x 外的点分成七点类。固定八个类标号 P，假设恰有 49 个外部顶点在 C 上的邻点标号集等于 P。第 143 篇为重数七的点提供了这样一族。],[Let C be an independent 400-set in a hypothetical degree-57 Moore graph. Use the seven-point classes of Paper 103 about x. Fix eight labels P and suppose exactly 49 exterior vertices have P as the labels of their neighbors in C. Paper 143 constructs such a family at a point of multiplicity seven.])
#sub([主要结论],[Result])
#b([把每个外部顶点写成一行，每列记录它在对应类中的唯一邻点。八列中任意一列的每个点都恰好出现七次。结论不依赖构造时选择哪两列。],[Represent an exterior vertex by a row whose entries are its unique neighbors in the indicated classes. In every one of the eight columns each point occurs exactly seven times, regardless of which columns generated the rows.])
#boxy(align(center,[$ sum_(u in C_i) f(u) = 49 $]))
#note(b([前置结果],[Background]) + [  ] + prior("103") + [ · ] + prior("143"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([固定一列 i 和其中一点 u。取另一列 j，把所有含 u 的行映射到它们在 j 列的点。映射是单射，因为两行若在这两列相同，就给两个不同的类内点提供了两个公共邻点。],[Fix a column i and an entry u. Choose another column j and map the rows containing u to their entries in j. This is injective. Two rows agreeing in both columns would provide two distinct common neighbors for a pair of different class points.])
#boxy(align(center,[$ f(u) <= 7 quad "and" quad 49 = 7 times 7 $]))
#b([每列有七个可选点。每行在该列恰出现一次，故七个次数的总和是 49。任何一个低于七都会导致总和不足。因此逐项取等。该均匀性将用于判断行对应的原图顶点是否相邻。],[Each column admits seven entries. Every row contributes exactly once, so the seven frequencies sum to 49. A single frequency below seven would force the total below 49. Equality follows entry by entry. This uniformity will determine adjacency between the original vertices represented by the rows.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([ArrayRowsMain.lean]). #b([关键定理],[Key declarations]) #code([frequency144]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
