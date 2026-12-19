#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([改动一个邻域即须更换全部邻域],[A change of neighborhood family replaces every row])
  set document(title:if zh {"改动一个邻域即须更换全部邻域"} else {"A change of neighborhood family replaces every row"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXXVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 177 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 177]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([给定 400 点独立集 C 及其外部诱导图。在所有保持二者的 57 度摩尔图补全中，只记录中心邻域组成的集合，不计这些邻域在 400 个位置的排列。用 S 与 T 分别表示原集合和补全集合。],[Fix an independent 400-set C and its induced exterior graph. For each degree-57 Moore completion preserving both, record the set of center neighborhoods without their ordering on the 400 positions. Let S and T denote the original and completed families.])
#sub([主要结论],[Result])
#b([要么 T 与 S 相等，要么两者完全无交。后一情形中，补全的 400 行自动给出原图 400 个不同紧邻集的编号。这里的相等允许中心位置重新编号。],[Either T equals S or the families are disjoint. In the latter case the 400 rows automatically index 400 distinct tight neighbors in the original graph. Equality here allows reindexing center positions.])
#boxy(align(center,[$ T = S quad "or" quad abs(T inter S) = 0 $]))
#note(b([前置结果],[Background]) + [  ] + prior("169") + [ · ] + prior("174") + [ · ] + prior("176"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([由第 176 篇所有行同类。若全是原点行，则 T 包含于 S。两者均有 400 个不同成员，所以相等。否则逐行选取产生它的紧邻集。同一紧邻集不能给出两个不同的行，因此这个选择是单射。],[Paper 176 makes the rows uniform in type. If they are point rows then T is contained in S. Each has 400 distinct members, forcing equality. Otherwise choose a tight neighbor producing each row. The same neighbor cannot produce two distinct rows, giving an injection.])
#boxy(align(center,[$ abs(S) = abs(T) = 400 $]))
#b([由第 174 篇，没有一个加入集能与原点邻域重合。于是保留任意一个原邻域已足以强制保留整个无序邻域族。只改变位置编号可能改变带标号的边表。],[Paper 174 excludes equality between any addition set and any original neighborhood. Thus retaining even one original row forces retention of the entire unordered family. A position permutation can still change a labeled edge list.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([BoundaryMain.lean]). #b([关键定理],[Key declarations]) #code([card177, frame177, disjoint177]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
