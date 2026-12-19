#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([第二种邻域族的唯一性与存在判据],[Uniqueness and existence of a second neighborhood family])
  set document(title:if zh {"第二种邻域族的唯一性与存在判据"} else {"Uniqueness and existence of a second neighborhood family"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXXVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 178 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 178]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([固定外部诱导图与独立中心 C。允许任意满足这些约束的 57 度摩尔补全。两个补全若具有相同的中心邻域族就合并计数。第二种指与原邻域族不同的选择。],[Fix the induced exterior graph and independent center C. Allow any degree-57 Moore completion subject to these constraints. Count completions together if their center neighborhood families agree. A second choice differs from the original family.])
#sub([主要结论],[Result])
#b([第二种邻域族若存在，必恰为全部紧交换加入集组成的族，因而唯一。它存在当且仅当 C 的紧交换度数为 400。这里不把外部顶点重新编号。],[A second family, if present, consists of exactly all addition sets of tight exchanges and is unique. It exists exactly when C has tight degree 400. Exterior vertices are kept labeled.])
#boxy(align(center,[$ T != S ==> T = {B without C : d(C,B) = 57} $]))
#note(b([前置结果],[Background]) + [  ] + prior("169") + [ · ] + prior("173") + [ · ] + prior("174") + [ · ] + prior("177"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([由第 177 篇，第二种选择给出 400 个不同紧邻集。第 169 篇断言这个编号没有遗漏。故每个紧邻集的加入集都在第二种选择中，反向包含由逐行分类给出。任何两个不同于 S 的选择因此相等。],[By Paper 177 a second choice yields 400 distinct tight neighbors. Paper 169 makes this list exhaustive. Thus each addition set occurs in that choice, and the reverse inclusion follows by row classification. Any two choices different from S therefore coincide.])
#boxy(align(center,[$ abs({B : d(C,B) = 57}) = 400 $]))
#b([反过来，取满 400 个邻集后按第 170 篇作点面替换。第 173 篇保证所得图满足摩尔条件，第 174 篇保证所得邻域族不同于原族。这给出存在方向的构造。并未证明两个图在任意重编号下不等价。],[Conversely index the 400 neighbors and perform Paper 170’s replacement. Paper 173 supplies the Moore condition and Paper 174 separates the resulting family from the original. This proves existence conditionally. Inequivalence under arbitrary graph relabeling is not claimed.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([LowerGapMain.lean]). #b([关键定理],[Key declarations]) #code([all178, unique178, criterion178]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
