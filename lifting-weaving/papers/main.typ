#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([由两类点生成四十九个外部顶点],[Generating 49 exterior vertices from two classes])
  set document(title:if zh {"由两类点生成四十九个外部顶点"} else {"Generating 49 exterior vertices from two classes"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXLIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 143 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 143]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([固定共同删点 x 与重数七的局部点 y。记其八点候选缺线为 P。在 P 中再取一点 j。第 103 篇把中心独立集除 x 外的点分成七点类。这里要构造的外部顶点恰好命中 P 上的八个类。],[Fix a common deletion x and a local point y of multiplicity seven. Write P for the candidate missing line of size eight and choose another point j on it. Paper 103 partitions the center minus x into classes of seven. We seek exterior vertices whose neighbors meet exactly the classes labeled by P.])
#sub([主要结论],[Result])
#b([分别从 y 类和 j 类各选一点，它们的唯一公共邻点给出一个双射。定义域是两类的笛卡尔积，值域是命中 P 的全部外部顶点，故恰有 49 个。],[Choosing one point from each of the y and j classes and taking their unique common neighbor gives a bijection from the product of the two classes onto all exterior vertices with label set P. There are exactly 49.])
#boxy(align(center,[$ 7 times 7 = 49 $]))
#note(b([前置结果],[Background]) + [  ] + prior("103") + [ · ] + prior("141") + [ · ] + prior("142"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([所选两点在中心内且不同，故不相邻。公共邻点 z 不在中心，也不能邻接 x，否则它将同时是两个不同的类标号。若 z 属于某个旧紧邻集，则选中的两点都被删除，旧线同时经过 y 和 j，与缺线定义矛盾。],[The chosen points are distinct and nonadjacent in the center. Their common neighbor z is outside the center. It cannot neighbor x, since it would be both class labels. Membership of z in an old tight set would remove both chosen points, placing y and j together on an old line, contrary to the definition of P.])
#boxy(align(center,[$ (u,v) arrow.r z arrow.r (u,v) $]))
#b([由第 142 篇，z 的标号集等于 P。反过来，每个命中 P 的外部顶点在两个指定类中分别只有一个邻点，否则有两个公共邻点。这给出逆映射。到此尚未使用这 49 个顶点之间的邻接关系。],[Paper 142 identifies the labels of z with P. Conversely each exterior vertex having label set P has precisely one neighbor in each specified class, since a second would violate uniqueness of a common neighbor. These two points give the inverse. No assumption on adjacency among the 49 vertices is used.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([WeavingMain.lean]). #b([关键定理],[Key declarations]) #code([at143, weave143, poolSize143]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
