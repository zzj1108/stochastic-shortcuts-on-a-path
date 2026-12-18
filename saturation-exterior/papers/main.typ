#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([平面之外的 2793 点分拆],[Partitioning the 2793 exterior vertices])
  set document(title:if zh {"平面之外的 2793 点分拆"} else {"Partitioning the 2793 exterior vertices"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 102 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 102]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(15.4pt,15pt))
#set par(leading:b(1.16em,0.91em))
  #sub([摘要],[Abstract])
#b([饱和紧交换族把中心集和射影平面之外的每个顶点唯一分给一条直线，每条直线恰分得 49 点。],[A saturated family assigns every vertex outside the center and the plane to exactly one line, with 49 vertices per line.])

#sub([构型与记号],[Configuration])

#b([设有限简单图每点度数为 57，相邻点无公共邻点，不同非邻点有唯一公共邻点。取 400 点独立集 $C$ 和 $x in C$。族 $L$ 含 57 个不含 $x$ 的 400 点独立集，每个都替换 $C$ 的 57 点，称为紧邻集。],[In a finite simple 57-regular graph, adjacent vertices have no common neighbor and distinct nonadjacent vertices have one. Fix an independent 400-set $C$ and $x in C$. Let $L$ consist of 57 independent 400-sets omitting $x$, each replacing 57 points of $C$. We call such exchanges tight.])

#b([由 #prior("101")，$P=N(x)$ 上的迹 $ell_B=P inter B$ 构成七阶射影平面。下文用成员名指代对应直线。],[By #prior("101"), the traces $ell_B=P inter B$ on $P=N(x)$ form a plane of order seven. We also refer to a line by the name of its member.])

#sub([外部的大小],[Counting the exterior])

#b([从 $x$ 出发，57 个邻点各引出 56 个二步终点。无三角形及公共邻点唯一性保证这些终点不重不漏。又因 $C$ 独立，它与 $P$ 不交。因此外部 $W$ 的大小是],[From $x$ each of 57 neighbors leads to 56 second neighbors. The common-neighbor rules ensure no overlap and no omissions. Independence separates $C$ from $P$, so the exterior $W$ has size])

$ abs(W) = 1 + 57 dot 57 - 400 - 57 = 2793. $

#pagebreak()
#top([2],[归属的唯一性],[Unique ownership])

#b([对每条线取其新增点中位于平面之外的部分，记为纤维。],[Take the additions of each exchange that lie off the plane. Call this set its fiber.])

$ F_B = B without (C union P), quad abs(F_B) = 57 - 8 = 49. $

#b([假设 $z$ 同属两个不同成员的纤维。它属于 $B$，又属于 $D$ 相对 $C$ 的新增部分。由 #prior("97") 的交集恒等式，下式右端位于平面内，矛盾。],[Suppose that $z$ lies in two distinct fibers. It belongs to $B$ and to the additions of $D$ over $C$. The intersection identity of #prior("97") places it on the plane, a contradiction.])

$ B inter (D without C) = ell_B inter ell_D. $

#b([纤维两两不交，且总大小为 $57 dot 49=2793$。它们都包含在 $W$ 内，因而并集等于 $W$。特别地，外部一点的归属只需检查它在哪个成员中出现。],[The fibers are disjoint subsets of $W$ with total size $57 dot 49=2793$. They exhaust $W$. In particular one can read the owner of an exterior vertex directly from membership in the family.])

#sub([核验范围],[Verification scope])
#code("size102 · sep102 · cover102")

#note(b([Lean 4.19 核验上述条件定理。Python 穷举霍夫曼–辛格尔顿图中的 1,500 组小参数类比，仅作交叉检查。],[Lean 4.19 checks the conditional results above. Python independently tests 1,500 smaller configurations in the Hoffman–Singleton graph as a cross-check.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
