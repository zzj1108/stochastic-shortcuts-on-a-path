#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([四十九至五十六条基线的补全定理],[Completion for families of 49 through 56 lines])
  set document(title:if zh {"四十九至五十六条基线的补全定理"} else {"Completion for families of 49 through 56 lines"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXLVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 148 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 148]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([设 C 是假设的 57 度摩尔图中的 400 点独立集，L 是共同删去 x 的紧邻集族，大小为 d。在 x 的 57 个邻点中，记各点所属紧邻集的数量为 r。第 146 篇表明只需找到一个重数七的点即可增加成员。],[Let C be an independent 400-set in a hypothetical degree-57 Moore graph. Write d for the size of a family L of tight neighbors omitting x. At each neighbor of x let r count the sets containing it. By Paper 146 a single multiplicity of seven permits an extension.])
#sub([主要结论],[Result])
#b([若 d 介于 49 与 56 之间，则可保留全部已有成员并扩充到 57 个。特别地，若 L 包含 C 的全部紧邻集且共同删去 x，则其大小至多为 48 或恰等于 57。],[Every family of size 49 through 56 extends to size 57 while retaining its original members. In particular a full neighborhood with a common deletion has size at most 48 or exactly 57.])
#boxy(align(center,[$ sum_y (r_y - 6)(r_y - 8) = (d - 48)(d - 57) $]))
#note(b([前置结果],[Background]) + [  ] + prior("97") + [ · ] + prior("98") + [ · ] + prior("146"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([由第 97、98 篇，重数总和为 8d，平方和为 d 乘以 d 加七的和。展开上式即得恒等式。右侧严格为负，而左侧只有重数七能贡献负数。所以必有一个点恰好属于七条旧线。],[Papers 97 and 98 give first moment 8d and second moment d times the sum of d and seven. Expansion gives the identity above. Its right side is negative in the stated range. Only a multiplicity of seven can make a negative summand on the left. Such a point must exist.])
#boxy(align(center,[$ 49 <= d <= 56 quad ==> quad (d - 48)(d - 57) < 0 $]))
#b([应用提升定理，新成员仍删去同一个 x。按与 57 的差归纳，直到族的大小达到 57。若已包含全部紧邻集，新成员不可能存在，故整个中间区间被排除。等式在 48 处右侧为零，该论证不排除 48。],[The lift still omits x. Induction on the distance to 57 therefore completes the family. If all tight neighbors are already included, no extension is possible, excluding the entire interval. At 48 the right side vanishes, so this argument leaves that endpoint open.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([IntervalMain.lean]). #b([关键定理],[Key declarations]) #code([interval148, extend148, dichotomy148]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
