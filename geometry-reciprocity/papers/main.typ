#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([固定外部图时单个邻域的分类],[Classifying a single row over a fixed exterior graph])
  set document(title:if zh {"固定外部图时单个邻域的分类"} else {"Classifying a single row over a fixed exterior graph"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXXV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 175 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 175]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([给定原图 G 与 400 点独立集 C。在同一顶点集上取另一个 57 度摩尔图 H，要求 C 仍独立且 C 外所有边与非边不变。把 H 中每个中心位置的邻点集称为一行。],[Start with G and an independent 400-set C. On the same vertices let H be a degree-57 Moore graph keeping C independent and preserving all edges and nonedges outside C. Call the neighborhood of each center position in H a row.])
#sub([主要结论],[Result])
#b([每一行必为 G 的某个原点邻域，或为 G 中某个紧邻集的加入集。这个分类无须假设 C 已饱和，也不要求位置保持原编号。],[Each row is an original point neighborhood in G or the addition set of a tight neighbor in G. Neither saturation nor preservation of the original indexing is assumed.])
#boxy(align(center,[$ R = N_G(y) quad "or" quad R = B without C $]))
#note(b([前置结果],[Background]) + [  ] + prior("81") + [ · ] + prior("164") + [ · ] + prior("174"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([一行中的任意两个标签在 H 有共同中心邻点，故不相邻且无外部公共邻点。外部图不变，这两个禁令也在 G 中成立。因此行内标签在原外部图中的闭邻域两两无交。],[Two labels in a row share a center neighbor in H. They are nonadjacent and have no exterior common neighbor. Both exclusions transfer to G through the unchanged exterior. Their closed neighborhoods in the original exterior graph are therefore pairwise disjoint.])
#boxy(align(center,[$ 57 times 50 = 2850 $]))
#b([若全部标签共有原中心邻点，则包含关系和两边同为 57 给出邻域相等。否则对这个非共点的 57 元打包使用已有交换等价定理，得到以该行为加入集的 400 点独立集。程序检验打包预算，完整分类由 Lean 证明。],[If all labels have a common center neighbor in G, inclusion and equal sizes give equality of neighborhoods. Otherwise the exchange equivalence for a nonconcurrent packing of size 57 produces an independent 400-set with this row as additions. The check concerns the packing budget. Lean proves the classification.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([ReciprocityMain.lean]). #b([关键定理],[Key declarations]) #code([rowPack175, classify175]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
