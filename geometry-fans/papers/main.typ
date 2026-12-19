#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([线与线外一点张成的唯一候选平面],[The only candidate plane spanned by a line and an external point])
  set document(title:if zh {"线与线外一点张成的唯一候选平面"} else {"The only candidate plane spanned by a line and an external point"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 165 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 165]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([固定中心 C 中一点 x 和不经过 x 的线 Y。连接 x 与 Y 的八点，将这八条连接线的并记为 F。问题是能否只根据这些已知点，唯一确定可能的删点平面。],[Fix a point x of the center C and a line Y missing x. Join x to the eight points of Y and write F for the union of these eight joining lines. Can these data alone determine a potential deletion plane?])
#sub([主要结论],[Result])
#b([F 恰有 57 点并包含 Y。任何同时包含 x 和 Y 的封闭 57 点集都等于 F。这个候选集无条件存在，但它自身是否封闭尚须检验。],[F has exactly 57 points and contains Y. Any closed 57-set containing both x and Y equals F. The candidate always exists, although its closure requires a separate check.])
#boxy(align(center,[$ abs(F) = 1 + 8 times 7 = 57 $]))
#note(b([前置结果],[Background]) + [  ] + prior("142") + [ · ] + prior("162") + [ · ] + prior("164"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([若两个不同的连接点给出同一条线，该线与 Y 共有两点，从而等于 Y，违背 x 在线外。故有八个不同标签。去掉 x 后，每条连接线贡献七个点，不同连接线的贡献无交。],[If two distinct endpoints yielded the same joining line it would share two points with Y and hence equal Y, putting x on Y. Thus the eight labels are distinct. Removing x leaves seven points per joining line, disjoint across lines.])
#boxy(align(center,[$ {x} union Y subset.eq F subset.eq P $]))
#b([若闭集 P 包含 x 与 Y，封闭性把每条连接线都放入 P。两边同为 57 点，故包含关系只能是等号。这样寻找平面就转化为检查一个指定集合。模型程序枚举固定平面上的所有这类生成对。],[If a closed P contains x and Y, closure includes each joining line in P. Both sets have size 57, forcing equality. Searching for a plane becomes a check on one specified set. The model enumerates every generating pair inside a fixed plane.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([FansMain.lean]). #b([关键定理],[Key declarations]) #code([size165, span165]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
