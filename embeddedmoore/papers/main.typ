#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([摩尔子图的外部分层与嵌入约束],[Distance layers and constraints on embedded Moore graphs])
  set document(title:if zh {"摩尔子图的外部分层与嵌入约束"} else {"Distance layers and constraints on embedded Moore graphs"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 57 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 57]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.7pt,14.8pt))
#set par(leading:b(1.04em,0.88em))
  #sub([摘要],[Abstract])
#b([假设一张 57 度直径二摩尔图包含 14 个两两分离的霍夫曼–辛格尔顿子图。我们证明，第 15 个子图由前 14 个唯一确定。再用子图外的顶点作为行，可得到一个有 15 列、每列 50 个符号的强度为二的正交阵。],[Suppose a degree-57 Moore graph of diameter two contains fourteen mutually separated Hoffman–Singleton subgraphs. We show that these fourteen determine a unique fifteenth. Taking vertices outside the family as rows then gives a strength-two orthogonal array with fifteen columns and fifty symbols per column.])
#sub([定义与主定理],[Definitions and main theorem])
#b([设 $G$ 为非空有限简单无向图，每点有 $k$ 个邻点。相邻点没有公共邻点，不相邻的两个异点恰有一个公共邻点。取整数 $r>=1$，记 $s=r^2+1$。本文考虑大小为 $s$、诱导子图为 $r$ 正则的点集。两个这样的点集称为分离，如果它们没有公共顶点，彼此之间也没有边。],[Let $G$ be a nonempty finite simple undirected graph of degree $k$. Adjacent vertices have no common neighbor and distinct nonneighbors have exactly one. For an integer $r>=1$, set $s=r^2+1$. Consider sets of $s$ vertices inducing an $r$-regular graph. Two such sets are separated if they are disjoint and no edge joins them.])
#boxy[#b([若 $k=r^2+r+1$，每个这样的点集恰好属于一个按包含关系极大的两两分离族。该族至多有 $2r+1$ 个成员，且大小不可能恰为 $2r$。任意含 $2r$ 个成员的分离族都能唯一地补足一个成员。],[If $k=r^2+r+1$, each such set lies in a unique inclusion-maximal separated family. Its size is at most $2r+1$ and cannot equal $2r$. Every separated family of size $2r$ has a unique extension by one member.])]
#b([小例子是霍夫曼–辛格尔顿图中的五边形。取 $r=2$、$k=7$，任意四个两两分离的五边形都能唯一补成五个。],[For example, take $r=2$ and $k=7$. Any four mutually separated pentagons in the Hoffman–Singleton graph extend uniquely to five.])

#b([在 $r=7$ 的情形，分层参数与上界 15 已见 Dalfó（2019）的图 3 和命题 4.2。本文从分层的等度性推导唯一补全和正交阵条件。],[For $r=7$, Dalfó (2019, Figure 3 and Proposition 4.2) records the layer parameters and the bound of fifteen. We derive the unique extension and the array condition from regularity within the layers.])
#note(b([57 度的全部推论均有前提。本文没有证明母图存在，也没有证明它必然包含任何指定的子图。],[The degree-57 conclusions are conditional. We establish neither existence of the host nor the presence of a prescribed subgraph in it.]))
#pagebreak()
#top([1],[三层分解与逐点邻接数],[Three layers and their neighbor counts])
#b([固定 $r<k$ 和满足上述条件的点集 $S$。从任一点出发，在 $G$ 中有 $k$ 个一步终点、$k(k-1)$ 个不折返的两步终点。由公共邻点条件，这些终点互异并覆盖其余各点，故全图有 $k^2+1$ 个点。],[Fix $r<k$ and a set $S$ as above. From any vertex in $G$ there are $k$ one-step and $k(k-1)$ nonbacktracking two-step walks. By the common-neighbor conditions their endpoints are distinct and cover all other vertices, giving $k^2+1$ vertices in total.])
#b([在 $S$ 内同样计数，恰好得到 $r^2=s-1$ 个终点。这证明任意两个异点在 $S$ 内有唯一的一步或两步路径。于是外点至多接触一个 $S$ 中的点，否则同一对点有两条短路。],[Inside $S$ the same count gives $r^2=s-1$ endpoints. Hence any two distinct members of $S$ have a unique path of length one or two in $S$. An exterior vertex has at most one neighbor in $S$, since two would give another short path.])
#sub([分层公式],[Layer formulas])
#b([分别以 $B,C$ 表示在 $S$ 中有一个、零个邻点的外点。每个 $a in S$ 的外邻点集 $F_a=N(a) without S$ 大小为 $k-r$，这些集合无重叠地覆盖 $B$。令 $t=k+r-s$，则],[Let $B$ and $C$ be the exterior vertices with one and zero neighbors in $S$, respectively. The sets $F_a=N(a) without S$ for $a in S$ partition $B$ and each has size $k-r$. Writing $t=k+r-s$, we obtain])
$ |B|=s(k-r), quad |C|=k^2+1-s-|B|=(k-r)t. $
#tab((1.5fr,1fr,1fr,1fr),b([顶点所在层],[Vertex layer]),[$S$],[$B$],[$C$],[$S$],[$r$],[$k-r$],[0],[$B$],[1],[$r^2-r$],[$t$],[$C$],[0],[$s$],[$k-s$])
#b([表中每行统计该层任一点在各层的邻点数，空层不使用。对外点 $x$，记 $d=|N(x) inter S|$。逐一数从 $x$ 到 $S$ 的短路，得到],[Each row counts neighbors of a vertex in the indicated layer. Omit empty rows. For an exterior vertex $x$, put $d=|N(x) inter S|$. Counting short paths from $x$ to $S$ gives])
$ s=d+d r+|N(x) inter B|. $
#b([三项依次来自直接相邻、经过 $S$ 和经过 $B$ 的路径。取 $d=1$ 或 $0$ 即得后两行。],[The terms count direct paths and paths through $S$ and $B$. Setting $d=1$ or $0$ gives the last two rows.])
#boxy[#b([因为 $B$ 非空，必须有 $k+r>=s$。若严格大于，则 $C$ 非空，最后一行进一步给出 $k>=s$。],[Since $B$ is nonempty, we need $k+r>=s$. Strict inequality forces $C$ to be nonempty, and the last row then requires $k>=s$.])]
#pagebreak()
#top([2],[邻点集间的匹配与唯一补全],[Fiber matchings and unique extension])
#b([每个 $x in C$ 在每个 $F_a$ 中恰有一个邻点，即 $x,a$ 的唯一公共邻点。若 $x in F_a$，则 $x$ 在 $F_b$ 中的邻点数为],[Each $x in C$ has one neighbor in every $F_a$, the unique common neighbor of $x$ and $a$. For $x in F_a$, the number of its neighbors in $F_b$ is])
#b([$ |N(x) inter F_b|=cases(0 & a=b " 或 " b in N(a),1 & "其他情形。") $],[$ |N(x) inter F_b|=cases(0 & "if " a=b " or " b in N(a),1 & "otherwise".) $])
#b([同一集合 $F_a$ 内的边会产生三角形。若 $a,b$ 相邻，则 $x$ 到 $b$ 已经有一条经 $a$ 的两步路径。其余情形中，$x,b$ 的唯一公共邻点必在 $F_b$。交换 $a,b$ 就得到两集合间的完美匹配。],[An edge in a fiber creates a triangle. If $a,b$ are adjacent, $x$ already reaches $b$ via $a$. Otherwise, for distinct $a,b$, the unique common neighbor of $x,b$ belongs to $F_b$. Interchanging $a,b$ gives a perfect matching between these fibers.])
#sub([为什么分离族有唯一的极大扩张],[Why the maximal extension is unique])
#b([现在取 $k=s+r$。由分层公式，$|C|=2r s$，且 $G[C]$ 为 $r$ 正则。能加入 $S$ 所在分离族的另一个成员 $T$ 必须完全落在 $C$ 中。它在内部已经用满每点的 $r$ 个邻点，又因内部两步可达而连通。所以 $T$ 是 $G[C]$ 的一个完整连通分量。],[Now take $k=s+r$. The formulas give $|C|=2r s$, with $G[C]$ regular of degree $r$. Any other member $T$ separated from $S$ lies in $C$. It uses all $r$ neighbors there at each of its vertices and is connected by the internal path count. Thus $T$ is a whole component of $G[C]$.])
#b([反过来，$G[C]$ 的每个 $s$ 点分量都符合条件，这些分量彼此分离。将它们全部加到 $S$ 上便得到唯一的极大族，总数至多为 $1+2r$。],[Conversely, every component of order $s$ qualifies, and these components are mutually separated. Adding them all to $S$ gives the unique maximal family, of size at most $1+2r$.])
#boxy[#b([若已有 $2r$ 个成员，除 $S$ 外的 $2r-1$ 个分量共用去 $(2r-1)s$ 个点。余下 $s$ 个点仍诱导 $r$ 正则图，故恰好给出最后一个成员。任何扩张只能使用这些点。],[With $2r$ members, the $2r-1$ components other than $S$ occupy $(2r-1)s$ vertices. The remaining $s$ still induce a regular graph of degree $r$. They form the last member, and no other vertices are available.])]
#sub([为何 14 个会迫使第 15 个出现],[Why fourteen force a fifteenth])
#b([取 $k=57,r=7$，固定第一个成员。远层有 700 个点，每点在层内有 7 个邻点。再取 13 个成员，占用 650 个点。余下 50 点诱导的图仍是 7 正则图，故恰为所求。],[Take $k=57,r=7$ and fix one member. The far layer contains 700 vertices of internal degree seven. Thirteen further members occupy 650 vertices. The remaining fifty still induce a graph of degree seven, giving precisely the required member.])
#pagebreak()
#top([3],[把外点写成正交阵],[An orthogonal array on the near layer])
#b([仍取 $k=s+r$。固定含 $S$ 的极大族，将每个成员作为一列，以 $B$ 的 $s^2$ 个顶点为行。先证明每列都能在每行填入唯一符号。],[Keep $k=s+r$. Use the members of the maximal family containing $S$ as columns and the $s^2$ vertices of $B$ as rows. We first show that every entry admits a unique symbol.])
#sub([每一列有相同的外邻点集],[A common set of rows])
#b([取另一成员 $T$。它与 $S$ 之间没有边，且它是 $G[C]$ 的完整分量，所以它的外邻点都在 $B$。对 $T$ 应用第 1 节的计数，外邻点也有 $s^2$ 个。因此两者的外邻点集相同。对每个 $x in B$，在 $T$ 列填入 $x$ 在 $T$ 中唯一的邻点。],[For another member $T$, no edge joins it to $S$, and it forms a component in $G[C]$. Thus all its exterior neighbors belong to $B$. Applied to $T$, the count in Section 1 gives $s^2$ such neighbors. The sets of exterior neighbors therefore coincide. In column $T$, enter the unique neighbor in $T$ of the row vertex $x in B$.])
#b([任取不同的两列 $T,U$ 和符号 $a in T,b in U$。两点不相邻，唯一公共邻点必在公共外邻点集 $B$ 中。它给出唯一一行出现有序对 $(a,b)$，这正是强度二、指数一的正交阵条件。],[Choose distinct columns $T,U$ and symbols $a in T,b in U$. The two vertices are nonadjacent. Their unique common neighbor lies in $B$ and gives the only row with entries $(a,b)$. This is the strength-two, index-one orthogonal array property.])
#sub([57 度情形的必要条件],[A necessary condition at degree 57])
#b([取 $r=7$。此时 $|S|=50$，$|B|=2500$，$|C|=700$。若有 14 个分离成员，加入第 15 个后得到下列正交阵。],[For $r=7$ we have $|S|=50$, $|B|=2500$ and $|C|=700$. If fourteen separated members exist, their unique completion yields])
#boxy[$ "OA"(2500,15,50,2). $]
#b([将每列的符号单独编号。任选两列作行列坐标，剩下 13 列各给出一个 50 阶拉丁方。与坐标列配对，保证每行每列的符号不重复。任意两张方的叠加又恰好出现所有符号对，所以它们两两正交。],[Use two columns as grid coordinates. Number each column’s symbols separately. The other thirteen columns give Latin squares of order fifty. Pairing with a coordinate prevents repeated entries in any row or column. Pairing any two squares gives each symbol pair once, so the squares are mutually orthogonal.])
#note(b([正交阵只是必要条件。例如，$B$ 内每个顶点必须有 42 个邻点。任取一列，这 42 个邻点的符号恰好遍历该顶点符号以外与它不相邻的 42 个符号，这是第 2 节的匹配规则。],[An array alone is only a necessary condition. For example, every vertex in $B$ must have 42 neighbors there. In each column their symbols must run through the 42 distinct nonneighbors of its own symbol, by the matching rule in Section 2.]))
#pagebreak()
#set text(size:b(13.8pt,14.1pt))
#set par(leading:b(0.95em,0.78em))
#top([4],[验证、算例与文献],[Verification, examples and references])
#b([Lean 4.19.0 以点集大小与内部度数定义 #code[Core]，用 #code[Pack] 表示一个指定成员及其余的两两分离成员。#code[Core.complete] 证明内部的短路唯一性。以下定理名均在 #code[Shortcuts.Horizon.Embedded] 中。],[In Lean 4.19.0, #code[Core] records size and internal degree. #code[Pack] distinguishes one member from the rest of a separated family. #code[Core.complete] checks the internal short-path rule. The namespace is #code[Shortcuts.Horizon.Embedded].])
#tab((1.2fr,2.5fr),b([结果],[Result]),b([Lean 声明],[Lean declarations]),b([分层],[Layers]),[#code[Core.sizes] · #code[quotient57]],b([唯一补全],[Extension]),[#code[Pack.fill] · #code[completion57]],b([极大族],[Maximal family]),[#code[Core.pack_iff] · #code[maximal57]],b([正交阵],[Array]),[#code[Core.array] · #code[array57]])
#b([Lean 验证到正交阵的配对性质。转写成拉丁方的步骤为书面证明。50 点 7 正则摩尔图的唯一性采用 Hoffman 与 Singleton 的经典结果。],[Lean verifies the array through the pair property. The conversion to Latin squares is a written argument. Identification of the order-fifty graph uses the classical uniqueness result of Hoffman and Singleton.])
#sub([独立枚举],[Independent enumeration])
#b([程序穷举彼得森图中的边和霍夫曼–辛格尔顿图中的五边形，对每个极大族检查全部列对。末列统计大小为 $2r$ 的分离族，各族都验证了唯一补全。57 度只核对商矩阵的算术关系。],[The program enumerates all edges in the Petersen graph and pentagons in the Hoffman–Singleton graph. It tests every column pair in every maximal family. The last column counts families of size $2r$, all verified to extend uniquely. For degree 57 only the quotient arithmetic is checked.])
#tab((1fr,1fr,1.3fr,1.6fr,1.6fr),[$k$],[$r$],b([成员数],[Sets]),b([极大族数],[Maximal]),b([部分族数],[Partial]),[3],[1],[15],[5],[15],[7],[2],[1260],[252],[1260])
#block({
 set text(size:11.5pt)
 set par(justify:false,leading:0.6em)
 [A. J. Hoffman & R. R. Singleton (1960). #link("https://people.orie.cornell.edu/dpw/orie6334/HoffmanS60.pdf")[On Moore graphs with diameters 2 and 3]. _IBM Journal of Research and Development_ 4, 497–504.

 C. Dalfó (2019). #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph]. _Linear Algebra and its Applications_ 569, 1–14.]
})
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
