#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([投影失配与六个可用中心],[Projection mismatches and six usable centers])
  set document(title:if zh {"投影失配与六个可用中心"} else {"Projection mismatches and six usable centers"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXXVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 136 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 136]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在共同删点平面中，固定阈值 k。若一条线的已选分支数加 k 至多为八，称它为稀线。假设稀线至多九条。取过 q 的两条保留满线 B 和 H，且至少 k 条保留满线经过 q。投影需要保持七种分支配对。],[In the common-deletion plane fix a threshold k. Call a line sparse when its selected arm count plus k is at most eight. Assume at most nine sparse lines. Let B and H be regular full lines meeting at q with at least k regular full lines there. Our projections must preserve all seven arm matchings.])
#sub([主要结论],[Result])
#b([给定 B 上异于 q 的点 r，总能取一条经过 r 的横线，使它在两条轴线之外的六个点全部给出保持配对的投影。],[For any r on B distinct from q, some transversal through r has six points off the two axes, all giving projections that preserve the matchings.])
#boxy(align(center,[$ 9 dot 8 = 72 quad "and" quad 4 dot 3 = 12 $]))
#note(b([前置结果],[Background]) + [  ] + prior("131") + [ · ] + prior("135"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([按交点 q 配对两条轴线的分支。若某个点投影失配，则由第 135 篇，它与投影中心所定的线必稀。不同失配点给出不同的稀线。两个不同的无不动点对合至少在四点上不同，因为失配点和它在两个对合下的像，加上其中一个像在另一个对合下的像，四者互异且均失配。],[Match arms at q. By Paper 135 each mismatch requires a sparse line through the center. Different mismatches require distinct lines. Two different fixed-point-free involutions disagree at four or more points. Starting from a disagreement, take both partners and then the opposite partner of one of them. These four points are distinct and all disagree.])
#boxy(align(center,[$ 7 - 6 >= 1 $]))
#b([第 131 篇说明至多六个中心经过至少四条稀线。经过 r 而异于 B 的七条线在 r 外不相交，所以至少一条避开全部例外点，允许 r 本身例外。扣除两轴交点后余六个中心。以其中一个作返回投影，六个复合置换固定 q 和 r，在余下六点上逐点给出六个不同的像。],[Paper 131 allows at most six centers on four or more sparse lines. The seven lines through r other than B are disjoint away from r, so one avoids every exception off r. Removing the two axis intersections leaves six centers. Returning via a fixed center gives six permutations fixing q and r, with six distinct images at each remaining point.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([CoverageMain.lean]). #b([关键定理],[Key declarations]) #code([good136, clean136, bundle136]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
