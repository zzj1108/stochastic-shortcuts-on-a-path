#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([奇数行和迫使 48 个共同删点邻集补全],[An odd row sum forces completion at size 48])
  set document(title:if zh {"奇数行和迫使 48 个共同删点邻集补全"} else {"An odd row sum forces completion at size 48"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 156 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 156]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([取独立集 C 中一点 x，任取 d 个删去 x 的紧邻集。在 x 的 57 个邻点上，每个集合给出一个八元块。用 r 表示各标签的出现次数。这里允许只选取一部分邻集。],[Choose x in an independent 400-set C and take any d tight neighbors omitting x. Each yields an eight-set on the 57 neighbors of x. Let r denote label multiplicity. The chosen family need not be maximal.])
#sub([主要结论],[Result])
#b([大小至少为 48 的族可保留全部原成员，在原图中补到 57。大小为 48 时，至少有一个标签的重数为七。此前二次矩单独使用时，在此处只能给出等号。],[Any such family of size at least 48 embeds in a family of size 57 in the same graph. At size 48 a label of multiplicity seven must occur. The quadratic moment bound alone reaches equality here.])
#boxy(align(center,[$ sum (r-6)(r-8) = (d-48)(d-57) $]))
#note(b([前置结果],[Background]) + [  ] + prior("97") + [ · ] + prior("98") + [ · ] + prior("146") + [ · ] + prior("148"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([由一次和 8d 与平方和 d(d+7) 得上式。假定没有七重标签，因重数至多为八，每项都非负。取 d 为 48 时总和为零，只可能出现六重和八重标签。],[The first and second moments are 8d and d(d+7), giving the identity. Without multiplicity seven all terms are nonnegative since r is at most eight. At d equal to 48 the sum vanishes, leaving only six and eight.])
#boxy(align(center,[$ sum_(y in B) r_y = 8 + (48-1) = 55 $]))
#b([任取一块 B，自身贡献八，其他块各交它一点。这八个偶数不可能加出 55。于是第 146 篇可从七重标签补出新邻集，得到 49 个后调用第 148 篇。由此排除了卡在 48 的极大族。],[In a block B the block itself contributes eight and each other block contributes one. Eight even multiplicities cannot sum to 55. Paper 146 adds a new neighbor from a sevenfold label, and Paper 148 completes the resulting 49. Thus a maximal family cannot stop at 48.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([ParityMain.lean]). #b([关键定理],[Key declarations]) #code([force156, extend156]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
