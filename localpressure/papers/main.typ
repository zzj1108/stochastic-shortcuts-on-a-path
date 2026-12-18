#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([失配邻域的端点度数约束],[Endpoint constraints in mismatch neighborhoods])
  set document(title:if zh {"失配邻域的端点度数约束"} else {"Endpoint constraints in mismatch neighborhoods"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXII  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 18 日],[WORKING MANUSCRIPT   /   18 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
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
  #sans(b([组合数学  /  网络优化   ·   第 72 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 72]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([在假设存在的 57 度摩尔图中，任意根的第二层分支作非平凡等分块，至少有 34 对失配。若每支至少分成四块，下界提高到 36。],[In a hypothetical degree-57 Moore graph, every proper nontrivial equal partition of the branches at any root has at least 34 failed pairs. With at least four blocks per branch the bound rises to 36.])

#sub([失配图上的覆盖],[A cover in the failure graph])
#b([每个根有 57 个分支，各含 56 个距离根为二的点。把每支分成 $b$ 个大小为 $d$ 的块，$b d=56$ 且 $1<b<56$。两支间的完美匹配若不能把每块映成整块，便在两支间连边。删去孤点，记点数、边数和最小度为 $s,e,m$。],[There are 57 branches of 56 vertices at distance two from the root. Use $b$ blocks of size $d$ per branch with $b d=56$ and $1<b<56$. Join two branches when their perfect matching fails to take blocks to blocks. After deleting isolated vertices let $s,e,m$ denote order, edge count and minimum degree.])

#boxy[#b([若 $(s-3)m<54$，则最小度点之间无边，并且有下式。],[If $(s-3)m<54$, minimum-degree vertices are independent and the following inequality holds.])]
$ s m(m+1) <= (2m+1)e. $
#b([由 #prior("71")，每条边至少有一端的度 $g$ 满足 $(s-3)g>=54$。于是度大于 $m$ 的点构成顶点覆盖。把这些点标为 1，其余标为 0，记标记为 $w$。],[By #prior("71"), every edge has an endpoint of degree $g$ with $(s-3)g>=54$. Thus vertices of degree above $m$ form a vertex cover. Give these vertices weight $w=1$ and the others weight zero.])

$ e <= sum_v g_v w_v <= (m+1) sum_v (g_v-m) = (m+1)(2e-s m). $
#b([第二步逐点成立。若 $g=m+j$ 且 $j>=1$，右边比左边多 $m(j-1)$。整理即得。],[The second inequality holds termwise. For $g=m+j$ with $j>=1$ the slack is $m(j-1)$. Rearrangement proves the claim.])

#pagebreak()
#top([1],[最小度的整数筛选],[The minimum-degree sieve])
#b([取度为 $m$ 的点及其任一邻点。由 #prior("70") 的端点界、度积界及平均界，加上握手公式，得到以下必要条件，其中 $q=floor(d/b)$。],[Choose a vertex of degree $m$ and any neighbor. Apply the endpoint, degree product and averaging bounds of #prior("70") together with the degree sum. Put $q=floor(d/b)$.])

$ 10 <= s <= 57, quad max(55+2m,s m)<=2e, quad m(s-1)>=56, $
$ d(57-s) <= (m-1)(d^2-(2q+1)d+b q(q+1)). $
#b([当 $s=57$ 时已有 $e>=38$。其余情形只需检验每个目标下界的前一个整数，因为上述条件随 $e$ 增大而放宽。下表列出覆盖检验之前的全部候选。],[Full support already gives $e>=38$. Otherwise it suffices to test one below each target since the inequalities relax as $e$ increases. The table lists all candidates before the cover test.])

#tab((1fr,1fr,1fr,1fr,1.6fr,2fr),[$b$],[$e$],[$s$],[$m$],[$(s-3)m$],[$(m+1)(2e-s m)$],[2],[33],[13],[5],[50],[6],[2],[33],[15],[4],[48],[30],[2],[33],[16],[4],[52],[10],[4],[35],[10],[7],[49],[0],[4],[35],[11],[6],[48],[28])
#b([每行倒数第二列小于 54，末列小于边数，故全被排除。其余允许的块数至少为七，已有下界 38。],[Every penultimate entry is below 54 and every final entry is below the edge count. All rows fail. Other admissible block counts are at least seven and already give 38.])

#note(b([Lean 直接从图的假设证明两条界。程序独立枚举整数条件。两块时 34 边仍留下 $(15,4),(17,4)$，未证明可实现。],[Lean derives both bounds from graph hypotheses. Independent enumeration leaves $(15,4),(17,4)$ at 34 edges for bisections. Realizability remains open.]))
#code("Split.cover72 · minimum72 · bound2 · bound4 · bound72")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
