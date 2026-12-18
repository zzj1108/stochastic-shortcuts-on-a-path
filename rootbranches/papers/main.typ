#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([摩尔图的根分支与分支间的完美匹配],[Root branches and perfect matchings in Moore graphs])
  set document(title:if zh {"摩尔图的根分支与分支间的完美匹配"} else {"Root branches and perfect matchings in Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 51 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 51]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
#b([把直径二摩尔图的一个顶点定为根，每一对分支之间都有完美匹配。这是已有的置换表示。本文从局部邻接条件出发，用 Lean 验证这一表示，并把分支间的直接路线和两步路线统一写成拉丁方。],[Rooting a diameter-two Moore graph gives a perfect matching between each pair of branches. We verify this known permutation representation in Lean directly from local adjacency conditions. We then encode the direct and two-step routes between two branches in one Latin square.])
#sub([定理　分支与路线表],[Theorem　Branches and route tables])
#b([设 $G$ 为有限非空简单无向图，每点度数均为 $k>=2$。相邻顶点没有公共邻点，不相邻的不同顶点恰有一个公共邻点。取任意根 $r$，记邻集为 $N$，令],[Let $G$ be a nonempty finite simple undirected graph, regular of degree $k>=2$. Adjacent vertices have no common neighbor, while distinct nonneighbors have exactly one. Choose any root $r$. With $N$ denoting neighborhoods, set])
$ A=N(r), quad B_a=N(a) without {r} quad (a in A). $
#b([这 $k$ 个分支 $B_a$ 把距根两步的顶点分成大小均为 $k-1$ 的独立集。若 $a!=b$，则 $B_a$ 与 $B_b$ 之间的边构成完美匹配。],[The $k$ branches $B_a$ partition the second layer into independent sets of size $k-1$. For distinct $a,b$ the edges between $B_a$ and $B_b$ form a perfect matching.])
#boxy[#b([以 $B_a$ 为行、$B_b$ 为列。若行列两点相邻，填 $b$。否则填唯一公共邻点所属分支的编号。这样得到一个 $k-1$ 阶拉丁方，每行、每列都把 $A without {a}$ 中每个符号恰好使用一次。],[Use $B_a$ as rows and $B_b$ as columns. Enter $b$ for adjacent endpoints. Otherwise enter the branch of the unique common neighbor. The resulting Latin square of order $k-1$ uses each symbol of $A without {a}$ exactly once in every row and column.])]
#tab((1fr,1.5fr,1.6fr,1.8fr),[$k$],b([全图点数],[Vertices]),b([分支大小],[Branch size]),b([匹配数 $binom(k,2)$],[Per root $binom(k,2)$]),[2],[5],[1],[1],[3],[10],[2],[3],[7],[50],[6],[21],[57],[3#h(2pt)250],[56],[1#h(2pt)596])
#note(b([在 57 度情形，每个根给出 57 个分支，每个分支有 56 个顶点。该结论以图的存在为前提。],[In degree 57 every root would give 57 branches of size 56. The assertion is conditional on existence.]))
#pagebreak()
#set text(size:b(15pt,15pt))
#set par(leading:b(1.05em,0.9em))
#top([1],[从根到完美匹配],[From a root to perfect matchings])
#sub([第二层的唯一归属],[A unique parent in the first layer])
#b([因为 $a$ 与 $r$ 相邻，$B_a$ 恰有 $k-1$ 个顶点。若 $x in B_a$ 也与 $r$ 相邻，则 $r,a,x$ 构成三角形。反之，任取 $x$ 既非根也不与根相邻，$r$ 与 $x$ 的唯一公共邻点就是 $x$ 的唯一父点。],[Since $a$ is adjacent to $r$, the branch $B_a$ has $k-1$ vertices. If $x in B_a$ were adjacent to $r$, then $r,a,x$ would form a triangle. Conversely, if $x$ is neither the root nor its neighbor, the unique common neighbor of $r$ and $x$ is the unique parent of $x$.])
#b([同一分支的两个顶点共享父点，故不能相邻。全图的顶点数为],[Two vertices in a branch share a parent, so they cannot be adjacent. The three layers together have size])
$ 1+k+k(k-1)=k^2+1. $
#sub([分支间的边],[Edges between branches])
#b([设 $a!=b$，$x in B_a$。因为 $x$ 的父点是 $a$，它不与 $b$ 相邻。$x$ 和 $b$ 有唯一公共邻点 $y$。由于 $x$ 不与 $r$ 相邻，$y$ 不可能是 $r$，故 $y in B_b$。这就给出了 $x$ 在目标分支内唯一的邻点。],[Fix $a!=b$ and $x in B_a$. Its parent is $a$, so $x$ is not adjacent to $b$. Let $y$ be the unique common neighbor of $x$ and $b$. Since $x$ is not adjacent to $r$, we have $y!=r$, and hence $y in B_b$. Thus $x$ has exactly one neighbor in the target branch.])
#b([交换两个分支，反向也有唯一邻点。因此匹配给出一对互逆的双射。],[Interchanging the branches gives the same uniqueness in reverse. The matching therefore defines mutually inverse bijections.])
#boxy[$ pi_(a b) : B_a arrow.r B_b, quad pi_(b a) = (pi_(a b))^(-1). $]
#b([给每个分支的顶点独立编号后，这些双射就可写成置换。],[Numbering the vertices of each branch separately turns the bijections into permutations.])
#block(above:12pt,below:4pt,image("tree.svg",width:100%))
#note(b([图 1　彼得森图中的根树和 $B_a$ 与 $B_b$ 之间的两条匹配边（绿色）。省略了与 $B_c$ 相接的两组匹配。],[Figure 1. Rooted tree in the Petersen graph, with the matching between $B_a$ and $B_b$ in green. The two matchings involving $B_c$ are omitted.]))
#pagebreak()
#top([2],[为什么路线表是拉丁方],[Why the route table is Latin])
#sub([每一格只有一种填法],[Each cell has a unique entry])
#b([取 $x in B_a$ 和 $y in B_b$，其中 $a!=b$。若 $x,y$ 相邻，它们就没有公共邻点，唯一的填法是直接路线的符号 $b$。否则它们恰有一个公共邻点 $z$。],[Fix $x in B_a$ and $y in B_b$ with $a!=b$. If adjacent, the endpoints have no common neighbor. Their only entry is the direct-route symbol $b$. Otherwise they have a unique common neighbor $z$.])
#b([这个 $z$ 不是根，也不能属于第一层。否则 $x,y$ 会有同一个父点。又因每个分支是独立集，$z$ 不属于 $B_a$ 或 $B_b$。于是它必在某个唯一的第三分支 $B_i$ 中。],[This $z$ cannot be the root. If it were in the first layer, it would be the parent of both $x$ and $y$. Independence rules out $B_a$ and $B_b$. Thus it lies in a unique third branch $B_i$.])
#sub([每个符号在每行每列恰出现一次],[Each symbol occurs once per row and column])
#b([固定行 $x$，让 $i$ 遍历 $A without {a}$。符号 $i$ 所在的列等于 $T_i (x)$，其中],[Fix a row $x$. For each $i in A without {a}$, the column carrying symbol $i$ is $T_i (x)$, where])
$ T_i = cases(pi_(a b) & " " i=b, pi_(i b) compose pi_(a i) & " " i!=b). $
#b([每个 $T_i$ 是一个双射或两个双射的复合。因此给定行和符号，列唯一。给定列和符号，行也唯一。结合每格的唯一性，即得拉丁方。],[Each $T_i$ is a bijection or the composition of two bijections. A row and a symbol thus determine one column. A column and a symbol determine one row by the inverse map. Together with uniqueness in each cell, this proves the Latin property.])
#boxy[#b([等价地，固定 $x$ 时，直接匹配与所有经第三分支的匹配复合恰好覆盖 $B_b$ 一次。这对每个有序分支对都要同时成立。],[Equivalently, at a fixed $x$, the direct matching and all compositions through a third branch cover $B_b$ exactly once. The condition holds simultaneously for every ordered branch pair.])]
#sub([一条可直接检验的推论],[A test on partial assignments])
#b([若两个不同的编号 $i,j$ 对应的映射把同一个 $x$ 送到同一个点，这组匹配就不可能扩充为摩尔图。若两条路线中有一条为直接路线，冲突给出三角形。否则两个中间点属于不同分支，形成四边形。],[If two distinct indices $i,j$ give the same image of $x$, these matchings cannot extend to a Moore graph. A collision with the direct route produces a triangle. Otherwise the two middle vertices lie in different branches and give a four-cycle.])
#pagebreak()
#set text(size:b(14pt,14.2pt))
#set par(leading:b(.94em,.78em))
#top([3],[算例、核验与已有工作],[Example, verification and context])
#b([在彼得森图中取三个分支 $a,b,c$。用直接匹配对齐 $B_a$ 与 $B_b$ 的编号。对角格必为 $b$，其余格必为 $c$。],[In the Petersen graph call the three branches $a,b,c$. Align the numbering of $B_a$ and $B_b$ by their direct matching. Diagonal entries are $b$ and the remaining entries must be $c$.])
#tab((1fr,1fr,1fr),[$B_a slash B_b$],[$y_1$],[$y_2$],[$x_1$],[$b$],[$c$],[$x_2$],[$c$],[$b$])
#sub([形式化范围与独立检查],[Formal scope and independent checks])
#b([Lean 4.19.0 从局部条件证明 #code[Moore.branch_partition]、#code[Moore.branch_equiv] 和 #code[Moore.route_latin]。最后一条用三元关系表示拉丁方，给定任意两项就唯一确定第三项。#code[Moore.root57] 给出 57 度条件推论。],[Lean 4.19.0 derives #code[Moore.branch_partition], #code[Moore.branch_equiv] and #code[Moore.route_latin] from the local hypotheses. The last expresses a Latin square by a ternary relation in which any two entries determine the third. #code[Moore.root57] specializes to degree 57.])

#b([独立程序在五边形、彼得森图及霍夫曼–辛格尔顿图上遍历每个根及每对有序异分支，共检查 2,170 张表、75,850 格。],[An independent program visits every root and ordered pair of distinct branches in the pentagon, Petersen graph and Hoffman–Singleton graph. It checks 2,170 tables and 75,850 cells.])
#tab((1fr,1fr,1fr,1fr),[$k$],b([根数],[Roots]),b([表数],[Tables]),b([格数],[Cells]),[2],[5],[10],[10],[3],[10],[60],[240],[7],[50],[2#h(2pt)100],[75#h(2pt)600])
#sub([文献与范围],[Context and scope])
#b([根分支匹配是已有的表示方法，见下列文献。本文验证其必要条件，尚未给出 57 度实例。],[Rooted matching representations are already used in the literature. Here we verify necessary conditions. We do not produce a degree-57 example.])
#block({
set text(size:11.8pt)
set par(justify:false,leading:0.65em)
[A. J. Hoffman & R. R. Singleton (1960). #link("https://people.orie.cornell.edu/dpw/orie6334/HoffmanS60.pdf")[On Moore graphs with diameters 2 and 3]. _IBM Journal of Research and Development_ 4, 497–504.

V. Faber & J. Keegan (2023). #link("https://arxiv.org/abs/2210.09577")[Existence of a Moore graph of degree 57 is still open]. arXiv:2210.09577v6.

P. Stankovski Wagner (2026). #link("https://arxiv.org/abs/2610.04815")[Less is Moore]. arXiv:2610.04815.]
})
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
