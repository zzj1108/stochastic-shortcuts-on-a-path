#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([两点翻转向整条基线的传播],[Propagation of reversals from two pivots])
  set document(title:if zh {"两点翻转向整条基线的传播"} else {"Propagation of reversals from two pivots"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXXVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 137 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 137]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([第 132 篇保留的满线在八点上有七个分支配对，每条边恰属于一个配对。对一个指定配对和一个点，定义翻转为固定该点及其搭档，并交换另外三对点的置换。我们要求置换把整个配对族映入自身。],[A regular full line carries seven arm matchings on eight points, with every edge in exactly one matching. Given a matching and a point, a reversal fixes that point and its partner while swapping the other three pairs. It must also preserve the whole family of matchings.])
#sub([主要结论],[Result])
#b([若两个不同点对每个配对都允许翻转，则所有点对每个配对都允许翻转。第 136 篇的条件保证高重数点具有这个性质。],[If each of two distinct pivots permits reversals for all matchings, then every point does. The conditions of Paper 136 supply this property at a pivot of high multiplicity.])
#boxy(align(center,[$ f^2 = "id" quad "and" quad f(z) = r $]))
#note(b([前置结果],[Background]) + [  ] + prior("129") + [ · ] + prior("132") + [ · ] + prior("136"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([先固定高重数点 q，令 r 是指定配对中 q 的搭档。第 136 篇给出六个保持配对族的置换，固定 q 和 r，因而保持指定配对。若置换交换余下的两点，就保持它们所在的配对。非恒等置换在余下六点没有不动点，因此该配对只能把 q 配给 r。第 129 篇的奇偶引理于是给出一个立方等于所需翻转的置换。],[Fix a high pivot q and its chosen partner r. The six maps of Paper 136 fix q and r, so preserve their matching. A transposed pair forces its matching to be invariant. A nonidentity map fixes no other point, so this matching also pairs q with r. The parity lemma of Paper 129 now gives a map whose cube is the required reversal.])
#boxy(align(center,[$ g_z = f compose g_r compose f $]))
#b([现在令 q、r 为两个已知支点，另取 z。用包含边 rz 的配对在 q 处翻转，得到对合 f。它把 z 送到 r。将任意目标配对经 f 搬到 r，在那里翻转，再经 f 搬回。这一共轭正好固定 z 及其目标搭档，交换其余三对。],[Now take two known pivots q and r and any other point z. Reverse at q in the matching containing rz. The resulting involution f sends z to r. Transport any target matching by f, reverse at r and transport back. This conjugate fixes z and its target partner and swaps the other three pairs.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([PivotMain.lean]). #b([关键定理],[Key declarations]) #code([pivot137, spread137]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
