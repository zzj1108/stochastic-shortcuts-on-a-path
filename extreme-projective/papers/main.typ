#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([饱和星心的删点平面与三点唯一性],[Deletion planes and triple uniqueness at a saturated hub])
  set document(title:if zh {"饱和星心的删点平面与三点唯一性"} else {"Deletion planes and triple uniqueness at a saturated hub"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 154 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 154]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([固定一个 400 点独立集 C，假定它有 400 个紧邻集。把每个邻集从 C 删去的 57 点称为平面。把每个外部点在 C 内的八个邻点称为一条线。这里的名称只表示关联关系。],[Fix an independent 400-set C with 400 tight neighbors. Call the 57 points deleted by each neighbor a plane. Call the eight neighbors in C of an exterior vertex a line. These names refer to incidence only.])
#sub([主要结论],[Result])
#b([每点恰在 57 个平面上。通过该点的两条不同线，恰由一个紧邻集同时加入对应的两个外部点。任意不共线三点确定唯一删点平面。],[Each point lies on 57 planes. For two distinct lines through it, exactly one tight neighbor adds both exterior labels. Each noncollinear triple determines a unique deletion plane.])
#boxy(align(center,[$ 57 times 8 = 456 $]))
#note(b([前置结果],[Background]) + [  ] + prior("81") + [ · ] + prior("101") + [ · ] + prior("153"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([固定 C 中一点 x。凡加入 x 的邻点的紧邻集都必须删去 x。由第 153 篇，x 的 57 个邻点各出现八次，每个删去 x 的集合贡献八次，故有 57 个这样的集合。第 101 篇给出这组八元块的点对唯一性。],[Fix x in C. Adding any neighbor of x forces deletion of x. By Paper 153 each of the 57 labels occurs eight times, and each deletion of x contributes eight incidences. This gives 57 blocks. Paper 101 supplies pair uniqueness on these blocks.])
#boxy(align(center,[$ binom(400,3) - 2850 binom(8,3) = 400 (binom(57,3) - 57 binom(8,3)) $]))
#b([对不共线三点，从第一点分别连向另外两点，得到两个不同的公共邻点。加入两者迫使三点全删。反过来，第 81 篇说明删掉三点必须加入这两个公共邻点。上式是独立的计数核对。这里未证明这种结构能嵌入摩尔图。],[Join the first point of a noncollinear triple to the other two. The two common neighbors are distinct. Adding both forces all three deletions, and Paper 81 forces both additions from these deletions. The displayed count is a separate consistency check. Embeddability in a Moore graph remains open.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([ProjectiveMain.lean]). #b([关键定理],[Key declarations]) #code([full154, plane154, triple154]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
