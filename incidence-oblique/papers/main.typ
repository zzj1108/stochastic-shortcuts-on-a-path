#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([六个投影的奇偶障碍],[A parity obstruction from six projections])
  set document(title:if zh {"六个投影的奇偶障碍"} else {"A parity obstruction from six projections"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 19 日],[WORKING MANUSCRIPT   /   19 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(13.6pt,14.1pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(0.93em,0.72em),justify:true,spacing:0.86em)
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
  #sans(b([组合数学  /  网络优化   ·   第 129 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 129]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([六个变换若在六点上逐点无重复地覆盖全体，并满足下述配对和二循环条件，则至少一个变换的三次方同时翻转三对点。],[Six maps acting sharply transitively on six points under the pairing and two-cycle conditions below include one whose cube reverses all three pairs.])

#sub([抽象化投影问题],[Abstracting the projection problem])

#b([设 $X$ 有六点，$m$ 是无固定点对合。用六个指标 $j$ 标记置换 $g_j$。对每个 $x$，六个 $g_j(x)$ 恰好遍历 $X$。各置换与 $m$ 交换，有固定点的置换只能是恒等置换。另要求],[Let $X$ have six points and $m$ be a fixed-point-free involution. Index permutations $g_j$ by six labels. For each $x$ their values run through $X$ exactly once. Each commutes with $m$, and only the identity may fix a point. Require also])

$ g_j^2(x)=x, quad g_j(x) != x quad arrow.r.double quad g_j(x)=m(x). $

#b([也就是说，二循环只能交换原配对。这些是投影与一条参考投影比较后需要核验的条件。此处独立证明六点引理。],[Thus every two-cycle respects the given matching. These conditions need checking when comparing projections with a reference map. Here we prove the six-point lemma separately.])

#pagebreak()
#top([2],[三对点的翻转次数],[Counting reversals])

#b([每对指定一个代表，标号为 $0,1,2$，它们的配对点依次标为 $3,4,5$。对每个置换，数有多少代表被送入后半组。每个代表贡献三次，总计九次，故某个置换的计数为奇数。],[Label one representative per pair by $0,1,2$ and their partners by $3,4,5$. Count how many representatives each permutation sends into the second half. Each representative contributes three times. The total is nine, so one permutation has odd count.])

#b([该置换不是恒等，故没有固定点。它在三对上诱导置换。若三对都固定，则全部翻转。若三对循环，三次迭代恰走完一圈，奇数次翻转使每点到达配对点。],[It is not the identity, so has no fixed point. If all three pairs are preserved individually, each is reversed. If the pairs cycle, three steps complete a circuit with an odd number of reversals.])

#b([余下情形只固定一对，该对必翻转。另两对间翻转总数为偶数，两步就回到原点，形成跨对二循环，矛盾。Lean 对三个代表的像作有限核验，并证明任意标号下的结论。],[Otherwise one pair is fixed and reversed. The other two pairs have even total reversal count, giving a forbidden cross-pair two-cycle. Lean checks the possible images of the three representatives and proves the result independently of labeling.])

#sub([核验范围],[Verification scope])
#code("finite129 · label129 · parity129")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
