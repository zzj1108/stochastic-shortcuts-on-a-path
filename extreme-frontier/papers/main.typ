#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([五十七邻集情形的 399 上界],[A bound of 399 in the 57-neighbor case])
  set document(title:if zh {"五十七邻集情形的 399 上界"} else {"A bound of 399 in the 57-neighbor case"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 151 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 151]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([考虑假设的 57 度直径二摩尔图。以 400 点独立集为顶点，两个集合各有 57 个点不属于对方时相邻。设集合族 M 中每个成员都能在族内从中心 C 至多两步到达，且 C 在族内恰有 57 个邻集。],[In a hypothetical degree-57 Moore graph of diameter two, join independent 400-sets if each has 57 points outside the other. Let every member of M be reachable internally within two steps of a center C with precisely 57 neighbors in M.])
#sub([主要结论],[Result])
#b([这种中心下 M 至多有 399 个成员。证明把第 150 篇分支矛盾的起点从 344 个带标号分支降至 342 个，不要求局部坐标。],[Under this center condition M has at most 399 members. The contradiction of Paper 150 now starts at 342 labeled arms instead of 344. No local coordinates are assumed.])
#boxy(align(center,[$ 1 + 57 + 341 = 399 $]))
#note(b([前置结果],[Background]) + [  ] + prior("132") + [ · ] + prior("137") + [ · ] + prior("150"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([若达到 342 个分支，由非满线至多贡献五个、满线至多贡献七个，满线数 F 至少为 29。至多 28 条非满线上不可能有九个点各至少出现七次。对每条线所含的入选点数 r 求和，下式将所需的 252 限制在 240 以内。故至多八个例外点，只需剔除至多四条含多个例外点的满线。],[At 342 arms, the caps of five on nonfull and seven on full lines force at least 29 full lines. Nine points cannot each lie on seven of the at most 28 nonfull lines. Summing the inequality below for selected counts r gives at most 240 against a required 252. Hence at most eight exceptional points require removing at most four full lines with multiple exceptions.])
#boxy(align(center,[$ 4 r <= 6 + r(r-1) quad 6 dot 28 + 9 dot 8 = 240 $]))
#b([当 F 为 29 至 34、35 至 39、至少 40 时，分别取阈值四、五、六。稀线数至多为 11、10、11。最后一档用第 132 篇的剔除两线界。每档都满足第 150 篇的双支点条件，故同样的投影翻转矛盾成立。],[For F from 29 to 34, 35 to 39 and at least 40 use thresholds four, five and six. Sparse-line counts are at most 11, 10 and 11 respectively. The last range uses the two-line removal bound of Paper 132. All three satisfy the two-pivot test of Paper 150, giving the same reversal contradiction.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([FrontierMain.lean]). #b([关键定理],[Key declarations]) #code([loss151, ceiling151, radius151]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
