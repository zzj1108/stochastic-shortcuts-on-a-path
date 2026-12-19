#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([删点重数的二阶矩与 320 度界],[Deletion moments and a degree bound of 320 off saturation])
  set document(title:if zh {"删点重数的二阶矩与 320 度界"} else {"Deletion moments and a degree bound of 320 off saturation"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 159 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 159]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([固定 400 点独立集 C，列出它的全部 d 个紧邻集。令 k 表示 C 中一点被删去的次数。第 158 篇说明，只要 k 达到 46，就可以在原图中补到 57。由于列表完整，这时 k 已等于 57。],[List all d tight neighbors of an independent 400-set C. Write k for the number of times a point of C is deleted. Paper 158 extends any such family of size at least 46 to 57 in the graph. The list is complete, so in this case k already equals 57.])
#sub([主要结论],[Result])
#b([紧交换度数至多为 320 或恰为 400。与第 153 篇相比，排除了 321 至 342 的所有整数。对每个点，删点重数至多为 45 或恰为 57。],[The tight degree is at most 320 or exactly 400. This removes all integers from 321 through 342 left by Paper 153. At each point the deletion count is at most 45 or exactly 57.])
#boxy(align(center,[$ sum k = 57 d, quad sum k^2 = d (8 d + 49) $]))
#note(b([前置结果],[Background]) + [  ] + prior("80") + [ · ] + prior("84") + [ · ] + prior("87") + [ · ] + prior("153") + [ · ] + prior("158"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([每个邻集删去 57 点。两个不同邻集共同加入唯一一点，由第 87 篇，两个删点集的交恰为该点在 C 内的八个邻点。计有序邻集对时，对角贡献 57d，其余贡献 8d(d−1)，得到平方和。],[Each neighbor deletes 57 points. Two distinct neighbors have one common addition. By Paper 87 the intersection of their deletions consists of its eight neighbors in C. Ordered pairs contribute 57d on the diagonal and 8d(d−1) elsewhere, giving the second moment.])
#boxy(align(center,[$ 0 <= sum (k-45)(k-57) = (d-400)(8d-2565) $]))
#b([逐点应用重数间隙并代入两个矩。若 d 小于 400，则八倍度数至多为 2565，取整得到 320。度数上限 400 来自第 80 篇。此结论只限制单个独立集的邻集数。],[Use the gap pointwise and substitute both moments. Below 400 the degree times eight is at most 2565, giving 320 by integrality. Paper 80 supplies the cap of 400. The bound concerns the degree of a single independent set.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([DeficiencyMain.lean]). #b([关键定理],[Key declarations]) #code([local159, moments159, degree159]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
