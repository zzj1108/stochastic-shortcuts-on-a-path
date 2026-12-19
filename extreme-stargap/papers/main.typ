#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([大分量的星形刚性],[Star rigidity of large components])
  set document(title:if zh {"大分量的星形刚性"} else {"Star rigidity of large components"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 152 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 152]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([考虑假设的 57 度摩尔图的紧交换图。其顶点是 400 点独立集，每条边表示各自恰有 57 个点在对方之外。第 150 篇给出 401 的一般分量界，但半径二的描述仍允许许多分支形态。],[Work in the tight exchange graph of a hypothetical degree-57 Moore graph. Vertices are independent 400-sets, adjacent when each has exactly 57 points outside the other. Paper 150 bounds component size by 401, but a radius-two description still allows many shapes.])
#sub([主要结论],[Result])
#b([每个至少含 400 个成员的连通分量都是星形。存在一个成员与所有其他成员相邻，每个其他成员的唯一邻集就是它。],[Every connected component of size at least 400 is a star. One member is adjacent to all the others, and each other member has this member as its unique neighbor.])
#boxy(align(center,[$ |M| >= 400 quad ==> quad M ≅ K_(1,|M|-1) $]))
#note(b([前置结果],[Background]) + [  ] + prior("90") + [ · ] + prior("95") + [ · ] + prior("148") + [ · ] + prior("151"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([用第 90 篇选取半径二中心。若没有可延伸的第一步，则已找到星心。否则共同删点条件成立，第 148 篇将第一层大小限制到至多 48 或恰好 57。后一种由第 151 篇排除。若至少有两条基线可延伸，第 88 篇限制每条至多贡献七个分支。],[Choose a radius-two center by Paper 90. If no first step extends we have a hub. Otherwise common deletion holds, and Paper 148 leaves at most 48 or exactly 57 first neighbors. Paper 151 excludes the latter. With two or more extendible bases, Paper 88 allows at most seven arms per base.])
#boxy(align(center,[$ 1 + 48 + 7 dot 48 = 385 $]))
#b([若只有一条基线能延伸而第一层另有成员，反向走两步即可由第 95 篇把该基线的度数限制在 57。故剩下的情形是第一层只有一个成员，它就是新的星心。星心度数至少 399，任何叶子若能继续前进，第 95 篇又会给出矛盾。],[With a single extendible base and another first neighbor, a reverse two-step walk bounds that base degree by 57 using Paper 95. The remaining case has only one first neighbor, itself the new hub. Its degree is at least 399, so any further step from a leaf contradicts Paper 95 again.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([StarGapMain.lean]). #b([关键定理],[Key declarations]) #code([hub152, star152]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
