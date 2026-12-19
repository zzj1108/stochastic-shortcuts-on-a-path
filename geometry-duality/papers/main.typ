#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([任意平面编号下的双重关联数],[Two incidence counts under arbitrary plane indexing])
  set document(title:if zh {"任意平面编号下的双重关联数"} else {"Two incidence counts under arbitrary plane indexing"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 169 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 169]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([考虑饱和中心 C。用 C 的 400 个点给全部紧邻集编号，编号与原有点线关联无须相容。记编号 i 的删点平面为 Dᵢ，加入标签集为 Aᵢ。后续将用这些标签集替换原来的点邻域。],[At a saturated center C index the tight neighbors by its 400 points, without imposing compatibility with incidence. Write Dᵢ for the deletion plane and Aᵢ for the addition set of index i. These sets will replace the old point neighborhoods.])
#sub([主要结论],[Result])
#b([任一无重复的 400 项紧邻集编号自动穷尽全部邻集。每个原点在 57 个删点平面内，每个外部标签在八个加入集内。这两个数对任意编号不变。],[Any injective list of 400 tight neighbors exhausts them. Each original point occurs in 57 deletion planes, and each exterior label in eight addition sets. Both counts are invariant under reindexing.])
#boxy(align(center,[$ abs({i : x in D_i}) = 57, quad abs({i : y in A_i}) = 8 $]))
#note(b([前置结果],[Background]) + [  ] + prior("80") + [ · ] + prior("153") + [ · ] + prior("154") + [ · ] + prior("168"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([等势的有限集合之间存在双射。把它在 C 之外任意延拓即可得到用于构造的全域函数。反过来，无重复编号的像有 400 项，若还有未列的邻集，加入它会违反第 80 篇的度数界。],[Finite sets of equal size admit a bijection. Extend it arbitrarily off C to obtain a total function. Conversely an injective indexing has image size 400. An omitted neighbor could be inserted, violating the degree bound of Paper 80.])
#boxy(align(center,[$ 400 times 57 = 2850 times 8 $]))
#b([在像上分别使用第 154 与 153 篇。限制单射仍为单射，故对像筛选后计数等于直接计数合格编号。程序在抽象平面模型中检查重编号不影响关联数。],[Apply Papers 154 and 153 to the image. An injection remains injective on a subset, so counting filtered images equals counting qualifying indices. The program checks reindexing invariance in an abstract incidence model.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([DualityMain.lean]). #b([关键定理],[Key declarations]) #code([index169, exhaust169, ranks169]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
