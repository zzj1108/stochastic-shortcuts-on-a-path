#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([大小为 47 时的整数余量障碍],[An integer obstruction at size 47])
  set document(title:if zh {"大小为 47 时的整数余量障碍"} else {"An integer obstruction at size 47"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 157 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 157]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([取 47 个共同删去 x 的紧邻集，仍以 r 表示 x 的邻点在这些集合中的重数。若没有七重标签，上一文的二次和不再为零。需要检查各个重数能否恰好用完这笔余量。],[Take 47 tight neighbors deleting x and let r count occurrences of a neighbor of x. In the absence of a sevenfold label the preceding quadratic sum is now positive. The question is whether the individual contributions can realize its exact value.])
#sub([主要结论],[Result])
#b([必有七重标签，故每个大小至少为 47 的共同删点族均能扩张到 57。此处只需要矩恒等式、重数上限和整数性来迫使七重标签出现。],[A sevenfold label must occur, so every common-deletion family of size at least 47 extends to 57. The forcing argument uses just the two moments, the multiplicity cap and integrality.])
#boxy(align(center,[$ sum (r-6)(r-8) = (47-48)(47-57) = 10 $]))
#note(b([前置结果],[Background]) + [  ] + prior("98") + [ · ] + prior("146") + [ · ] + prior("156"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([假设没有七重标签。各项均非负，故单项不能超过十。重数为零至三时，贡献分别是 48、35、24、15，全部超限。六重与八重没有贡献，只剩五重与四重。],[Suppose no label has multiplicity seven. Each nonnegative contribution is at most ten. Multiplicities zero through three contribute 48, 35, 24 and 15, respectively, all too large. Six and eight contribute zero, leaving only five and four.])
#boxy(align(center,[$ 3 a + 8 b = 10 $]))
#b([令 a 和 b 分别为五重与四重标签数。若 b 为零，十不能被三整除。若 b 为一，余下二也不能被三整除。更大的 b 已超限。于是存在七重标签，通过第 146 篇补到 48 后用第 156 篇结束。],[Let a and b count fivefold and fourfold labels. If b is zero, ten is not divisible by three. If b is one, the remainder two also fails. Larger b overshoots. A sevenfold label therefore exists. Apply Paper 146 to reach 48 and Paper 156 to finish.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([RemainderMain.lean]). #b([关键定理],[Key declarations]) #code([force157, extend157]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
