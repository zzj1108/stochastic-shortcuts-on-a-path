#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([超过 401 个成员时的中心结构],[The center of a family larger than 401])
  set document(title:if zh {"超过 401 个成员时的中心结构"} else {"The center of a family larger than 401"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXLIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 149 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 149]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在假设的 57 度摩尔图的 400 点独立集紧交换图中，取一个中心 C。设 M 包含其全部紧邻集，并且 M 的每个成员都能在 M 内从 C 用至多两步到达。记第一层为 L，其中可继续走一步而不返回 C 的成员组成 K。],[Fix a center C in the tight exchange graph on independent 400-sets in a hypothetical degree-57 Moore graph. Suppose M contains all neighbors of C and reaches each member internally in at most two steps. Let L be the first layer and K its members permitting a nonreturning second step.])
#sub([主要结论],[Result])
#b([如果 M 有超过 401 个成员，则 L 必须恰有 57 个成员，并且它们都删去了 C 中的同一点。],[If M contains more than 401 members, the first layer must have exactly 57 members and all of them omit a common point of C.])
#boxy(align(center,[$ |M| > 401 quad ==> quad |L| = 57 $]))
#note(b([前置结果],[Background]) + [  ] + prior("80") + [ · ] + prior("88") + [ · ] + prior("95") + [ · ] + prior("148"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([若 K 为空，中心度数至多 400 即可。否则由第 95 篇，一条非返回两步路径强制整个第一层共同删点。第 148 篇留下两种可能，即至多 48 或恰好 57。考虑前者。若仅 B 可延伸且第一层只有 B，按 B 的度数界，族至多有 401 个成员。],[When K is empty the degree bound of 400 suffices. Otherwise Paper 95 propagates a common deletion from a nonreturning path. Paper 148 leaves at most 48 or exactly 57 neighbors. Consider the former. If B alone extends and is the sole first neighbor, the degree bound at B gives at most 401 members.])
#boxy(align(center,[$ 1 + 48 + 7 dot 48 = 385 $]))
#b([若仅 B 可延伸但另有第一层成员 D，从 B 经 C 到 D 可用第 95 篇，将 B 的度数压至 57。若至少两个成员可延伸，第 88 篇把每条基线的分支数限制为七，上式给出 385。因此所有小度数情形均不超过 401。],[If only B extends but another neighbor D exists, the path from B via C to D bounds the degree at B by 57 using Paper 95. If at least two bases extend, Paper 88 limits each contribution to seven, giving 385 as above. All small-degree cases therefore have at most 401 members.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([LayersMain.lean]). #b([关键定理],[Key declarations]) #code([layers149]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
