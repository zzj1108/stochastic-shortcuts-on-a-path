#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([单个候选平面的 49 重投影判据],[A fiber test for one candidate plane])
  set document(title:if zh {"单个候选平面的 49 重投影判据"} else {"A fiber test for one candidate plane"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 166 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 166]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([取中心 C 中一点 x 与不经过它的线 Y，记第 165 篇的候选平面为 F。将 Y 的八点分别与 x 连接，所得八个标签组成投影。所有具有相同投影且不过 x 的线构成一组。],[Take a point x of C and a line Y missing it. Write F for the candidate of Paper 165. Joining the eight points of Y to x gives a projection of eight labels. Group together lines missing x with exactly this projection.])
#sub([主要结论],[Result])
#b([下列条件等价。F 封闭。存在删去 x 并加入 Y 的标签的紧邻集。该投影组恰有 49 条线。判据对单个候选成立，毋须预设所有平面同时存在。],[Three conditions are equivalent. F is closed. A tight neighbor deletes x and adds the label of Y. The projection group has size 49. This applies to one candidate without presupposing simultaneous existence of all planes.])
#boxy(align(center,[$ F " closed" <=> abs(Q) = 49 $]))
#note(b([前置结果],[Background]) + [  ] + prior("146") + [ · ] + prior("155") + [ · ] + prior("164") + [ · ] + prior("165"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([若 F 封闭，第 164 篇重建交换，整条 Y 被包含，故其标签被加入。若有这样的交换，它的删点平面包含 x 与 Y，第 165 篇迫使它等于 F。对于此交换，第 155 篇把投影组识别为除去过 x 的八条线后余下的加入标签。],[If F is closed, Paper 164 reconstructs the exchange. Containment of Y forces its label to be added. Conversely any such exchange has a deletion plane containing x and Y, necessarily F by Paper 165. Paper 155 identifies the group with the additions remaining after removing the eight lines through x.])
#boxy(align(center,[$ 57 - 8 = 49 $]))
#b([反过来，若组大小为 49，则第 146 篇的构造产生一个删去 x 的紧邻集，且该组全部在加入集中。因此原线的标签也在其中。复算在一个抽象平面内核对分组，未使用摩尔图实例。],[Conversely at size 49 the construction of Paper 146 yields a neighbor deleting x and adding the whole group, including the original label. The check tests grouping inside an abstract plane without a Moore graph instance.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([ReconstructionMain.lean]). #b([关键定理],[Key declarations]) #code([through166, fiber166]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
