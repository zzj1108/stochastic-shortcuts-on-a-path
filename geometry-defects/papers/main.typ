#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([一个补全中不能混用点行与平面行],[Point and plane rows cannot mix in one completion])
  set document(title:if zh {"一个补全中不能混用点行与平面行"} else {"Point and plane rows cannot mix in one completion"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXXVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 176 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 176]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([沿用第 175 篇的固定外部图补全。点行是原图中心点的邻域，平面行是紧邻集的加入集。前文给出逐行分类，但没有排除只替换部分位置的可能。],[Use the fixed-exterior completion of Paper 175. Point rows are original center neighborhoods and plane rows are addition sets of tight neighbors. The rowwise classification left partial replacement to be tested.])
#sub([主要结论],[Result])
#b([一个补全的全部 400 行必须同属一类。不同位置给出的行互异，且两两恰交一个外部标签。即使原图有紧邻集，也不能把一个新平面行与一个原点行同时装入补全。],[All 400 rows of a completion have the same type. Distinct positions give different rows meeting in one exterior label. Even if tight neighbors exist, a new plane row cannot be combined with an original point row.])
#boxy(align(center,[$ i != j ==> abs(R_i inter R_j) = 1 $]))
#note(b([前置结果],[Background]) + [  ] + prior("174") + [ · ] + prior("175"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([中心位置独立，两个不同位置的唯一短路径必为两步，故有唯一共同邻点。由于每行有 57 项，重复行的交数过大。这同时排除了两个不同位置使用同一行。],[The center is independent. The unique short route between distinct positions has length two, giving exactly one common neighbor. Equal rows would intersect in 57 labels, so the row assignment is injective.])
#boxy(align(center,[$ abs(N_G(x) inter (B without C)) in {0,8} $]))
#b([若存在一点行，则第 174 篇既排除该行也是平面行，又排除任何其他行是平面行。若没有点行，则逐行分类直接给出全部为平面行。这个结论依赖外部图固定的条件。],[If a point row occurs, Paper 174 excludes its also being a plane row and excludes any other plane row. In the absence of point rows the rowwise classification forces all rows to be plane rows. The fixed exterior is essential to the argument.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([DefectsMain.lean]). #b([关键定理],[Key declarations]) #code([rows176, inj176, pure176]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
