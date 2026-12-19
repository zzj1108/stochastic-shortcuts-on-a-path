#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([紧交换度数的 342 与 400 间隙],[The gap between tight degrees 342 and 400])
  set document(title:if zh {"紧交换度数的 342 与 400 间隙"} else {"The gap between tight degrees 342 and 400"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 153 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 153]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([设 C 为假设的 57 度摩尔图中的 400 点独立集，L 为它的全部紧邻集，大小为 d。每次紧交换加入和删去各 57 个点。对 C 外的每点，记录有多少邻集加入它，记作负载 r。],[Let C be an independent 400-set in a hypothetical degree-57 Moore graph. Let L contain all its tight neighbors and have size d. Each exchange adds and deletes 57 points. The load r of an exterior point counts neighbors adding it.])
#sub([主要结论],[Result])
#b([紧交换度数至多为 342 或恰好等于 400。后一种情形下每个外部点都恰好被加入八次。特别地，第 152 篇中的星心不能有 399 个邻集。],[The tight degree is at most 342 or exactly 400. In the latter case every exterior point is added exactly eight times. In particular the hub of Paper 152 cannot have degree 399.])
#boxy(align(center,[$ (d - 342)(d - 400) >= 0 $]))
#note(b([前置结果],[Background]) + [  ] + prior("80") + [ · ] + prior("87") + [ · ] + prior("123") + [ · ] + prior("152"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([第 87 篇限制每个负载至多为八。若恰为七，第 123 篇会补出第八个邻集，与已经列出全部邻集矛盾。所以对每个点，下式左端关于负载的二次项非负。对 2850 个外部点求和。],[Paper 87 bounds each load by eight. A load of seven triggers the completion theorem of Paper 123, contradicting completeness of the list. Thus the summand below is nonnegative. Sum over the 2850 exterior points.])
#boxy(align(center,[$ sum (r-6)(r-8) = d(d+56) - 14 dot 57 d + 48 dot 2850 $]))
#b([这里的一次和与平方和来自第 80 篇。因式分解即得所述间隙，且度数不超过 400。当 d 为 400 时，总负载恰好等于所有点同时达到八的总和，故逐点取等。该定理未排除最大度数本身。],[The moments come from Paper 80. Factoring gives the gap since the degree is at most 400. At 400 the total load equals the sum of the individual caps, forcing equality everywhere. This does not rule out the maximum degree itself.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([UniformMain.lean]). #b([关键定理],[Key declarations]) #code([gap153, uniform153, exactHub153]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
