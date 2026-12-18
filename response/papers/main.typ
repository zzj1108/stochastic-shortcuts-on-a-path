#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([单位捷径的距离收益与直径二图的刻画],[Distance gains from unit shortcuts characterize diameter at most two])
  set document(title:if zh {"单位捷径的距离收益与直径二图的刻画"} else {"Distance gains from unit shortcuts characterize diameter at most two"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XLIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 18 日],[WORKING MANUSCRIPT   /   18 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(15.5pt,15.4pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(1.17em,1.0em),justify:true,spacing:1.08em)
  show math.equation.where(block:true): set block(above:1.12em,below:1.12em)
  let sub(c,e)=block(above:18pt,below:12pt,inset:(top:6pt,bottom:4pt),sans(b(c,e),sz:12.7pt))
  let top(i,c,e) = block(above:0pt,below:19pt, [#sans(i,sz:17pt)#h(12pt)#sans(b(c,e),sz:17.4pt,color:deep)])
  let boxy(it)=block(width:100%,fill:rgb("#edf6f5"),stroke:(left:2.4pt+teal),inset:(x:12pt,y:10pt),above:12pt,below:12pt,it)
  let tab(n,..items) = block(width:100%,above:12pt,below:12pt,{
    set text(size:b(13pt,13pt))
    table(columns:n,inset:9pt,align:center+horizon,stroke:(x,y)=>(bottom:.45pt+linecol),fill:(x,y)=>if y==0 {rgb("#e1f0ee")},..items)
  })
  let note(body)=block(above:7pt,below:10pt,inset:(top:7pt),text(size:b(12.6pt,12.8pt),fill:teal,body))
  let code(body)=text(font:"DejaVu Sans Mono",size:11.1pt,fill:teal,body)
  let repo="https://github.com/zzj1108/stochastic-shortcuts-on-a-path/"
  let prior(n)=link(repo+"blob/main/papers/"+n+".md",text(fill:teal,b([第 #n 篇],[Paper #n])))
  [
  #sans(b([组合数学  /  网络优化   ·   第 43 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 43]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([#prior("41") 的路径结论鼓励集中开通概率。在哪些网络上分配方式完全无关？我们用每条缺边的确定性收益刻画一个精确的图类，并推出该类图上对任意联合开通分布的线性公式。],[On paths, #prior("41") favors concentration. In which networks can the choice of allocation become irrelevant? We characterize a graph class by the deterministic gain of every missing edge and derive a linear response for arbitrary joint activation laws.])
#sub([定理　单位加边检验],[Theorem　A unit insertion test])
#b([令 $G$ 为有限连通简单无向图，边长为一。用 $D(G)$ 表示所有有序点对的距离之和。对每条缺边 $a b$ 定义],[Let $G$ be a finite connected simple undirected graph with unit edges. Write $D(G)$ for the sum of distances over all ordered pairs. For a missing edge $a b$ put])
$ g(a,b)=D(G)-D(G+a b). $
#boxy[$ "diam"(G)<=2 quad <==> quad forall a b in E(overline(G)), g(a,b)=2. $]
#b([直径至多为 2 时，只有 $(a,b)$ 和 $(b,a)$ 各省一步。完全图没有缺边，右侧按空集上的全称命题理解。],[At diameter at most two, only $(a,b)$ and $(b,a)$ improve, each by one hop. The right side is vacuous for complete graphs.])
#pagebreak()
#top([1],[逐对的证明],[Proof by ordered pairs])
#b([记原距离为 $d$，加边后为 $d'$。最短路可选作简单路，新边至多经过一次。按不使用、正向使用、反向使用三种可能分解。],[Write $d$ for the original metric and $d'$ for its update. A shortest path may be simple, so it uses the new edge at most once. Splitting by nonuse and the two orientations gives])
$ d'(x,y)=min{d(x,y), d(x,a)+1+d(b,y), $
$ d(x,b)+1+d(a,y)}. $
#b([三项都由具体的行走路线实现，故即使拼接后出现重复顶点，该公式也成立。此更新的最短路正确性来自 #code[Shortcuts.insertExact]。],[Each term is realized by a walk. Repeated vertices in the concatenation do not affect the argument. The shortest-path update is certified by #code[Shortcuts.insertExact].])
#b([加边永不增加距离。缺边的两个方向原距离至少为二，现在都是一，所以总收益至少为二。若所有距离至多为二，其余点对中凡距离为二者仍不相邻，距离为一或零者也不变。反过来，若存在距离至少为三的点对，补上这条边，仅两个方向合计就至少节省四步。],[Insertion never increases distance. Both orientations of the missing edge drop from at least two to one, giving total gain at least two. If all distances are at most two, every other distance-two pair stays nonadjacent. Distances zero and one are unchanged. Conversely, joining a pair at distance at least three saves at least four steps on its two orientations alone.])
#pagebreak()
#top([2],[任意相关开通的推论],[Corollary for dependent openings])
#b([令 $F$ 为已开通的不同缺边集合。原图直径至多为二时，沿任意次序逐一加入它们，直径始终至多为二，且下一条仍是缺边。因此],[Let $F$ be a set of distinct active nonedges. If the original diameter is at most two, insert them in any order. Diameter stays at most two and every next edge remains absent. Thus])
$ D(G+F)=D(G)-2|F|. $
#b([若 $n$ 为顶点数，随机选两个独立均匀顶点，记候选边的边际开通概率为 $p_e$。由期望线性性，平均距离为],[For $n$ vertices and two independent uniform draws, let $p_e$ denote marginal activation rates. By linearity the mean distance is])
#boxy[$ (D(G)-2 sum_e p_e)/n^2. $]
#b([例如星图的任意两片叶子之间增设捷径，都只缩短该对叶子的距离。不能将这个结论推广至任意路径，四点路径的两个端点已经构成反例。],[For example, joining two leaves of a star changes only their mutual distance. The endpoints of the four-vertex path already show why arbitrary paths behave differently.])
#note(b([Lean 4.19.0 直接核验单边定理及逐对结论。随机公式是上面的求和推论。脚本遍历 2 至 5 点的全部有标号连通图。],[Lean 4.19.0 checks the single-edge theorem and pointwise claim. The random formula follows by summation as above. The script enumerates all connected labeled graphs on two through five vertices.]))
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
