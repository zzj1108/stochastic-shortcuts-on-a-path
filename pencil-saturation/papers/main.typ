#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([441 取等的两层饱和条件],[Layer saturation at equality in the 441 bound])
  set document(title:if zh {"441 取等的两层饱和条件"} else {"Layer saturation at equality in the 441 bound"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXXIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 139 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 139]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在假设的 57 度摩尔图中，考虑 400 点独立集的紧交换图。相邻集合各有 57 个点不属于对方。设 M 在中心 C 的两步范围内，包含 C 的所有紧邻集。对每个邻集 B，记从 B 出发且不返回 C 的族内下一步集合为它的分支族。],[In the tight exchange graph of independent 400-sets in a hypothetical degree-57 Moore graph, adjacent sets each lose 57 points. Suppose M lies within two steps of C internally and contains every neighbor of C. For each such B take its family of next steps in M excluding C.])
#sub([主要结论],[Result])
#b([若 M 有 441 个成员，则中心恰有 55 个邻集，它们共同删去一点。每个邻集贡献七个分支，合并后恰有 385 个不同成员。],[If M has 441 members, the center has exactly 55 neighbors sharing a deleted point. Each contributes seven next steps and their union has exactly 385 distinct members.])
#boxy(align(center,[$ 441 = 1 + 55 + 55 dot 7 $]))
#note(b([前置结果],[Background]) + [  ] + prior("88") + [ · ] + prior("95") + [ · ] + prior("100") + [ · ] + prior("138"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([令 L 为第一层，K 为其中可以继续前进的邻集。若 K 为空，第 80 篇的度数界使总数至多 401。否则第 100 篇给出第一层至多 55 或恰为 57。后者由第 138 篇排除。若仅一条基线可延伸，它和中心的度数至少有一个至多八，另一个至多 400，总数至多 408。],[Let L be the first layer and K its extendible members. If K is empty, Paper 80 gives at most 401 members. Otherwise Paper 100 leaves at most 55 neighbors or exactly 57. Paper 138 excludes 57. If just one base extends, one endpoint of its edge to C has degree at most eight and the other at most 400, giving at most 408 members.])
#boxy(align(center,[$ 441 <= 1 + |L| + 7 |K| <= 441 $]))
#b([至少两个可延伸邻集存在时，第 88 篇把每个分支数限制为七。两端相等迫使 K 就是 L，且每个局部上界都取等。并集基数等于分支数之和，故不能重复计数。第 95 篇把任一非返回两步路径的公共点推广为整层的共同删点。],[With two or more extendible bases, Paper 88 bounds each family by seven. Equality forces K to equal L and every local bound to be tight. The union has size equal to the sum, so no repetitions occur. Paper 95 propagates the pin of any nonreturning two-step path to a common deletion across L.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([SaturationMain.lean]). #b([关键定理],[Key declarations]) #code([equality139]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
