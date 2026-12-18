#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([摩尔图分支置换的局部检验与逆构造],[Local tests and reconstruction for Moore graph permutations])
  set document(title:if zh {"摩尔图分支置换的局部检验与逆构造"} else {"Local tests and reconstruction for Moore graph permutations"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 52 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 52]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #set text(size:b(14.7pt,14.4pt))
  #set par(leading:b(1.03em,0.82em))
  #sub([摘要],[Abstract])
#b([给定根的各个分支之间的匹配置换，怎样判定它们是否拼成一张直径二摩尔图？我们用分支间的一步和两步路线计数表给出充要条件。在每张表中，任意删去一行和一列后，只需核验其余元素都等于一。],[Given matchings between branches of a rooted tree, when do they complete a diameter-two Moore graph? We give an exact test using tables of short routes. In each table we may omit an arbitrary row and column and check that every remaining entry is one.])
#b([这里的摩尔图是有 $k^2+1$ 个顶点、度数为 $k$ 且直径为二的简单无向正则图。],[Here a Moore graph is a simple undirected $k$-regular graph of diameter two on $k^2+1$ vertices.])
#sub([由置换构造候选图],[Building the candidate graph])
#b([设分支集 $I$ 有 $k>=2$ 个元素，标号集 $A$ 有 $n=k-1$ 个元素。对不同的 $i,j in I$，给定置换 $P_(i j)$ 及其逆 $P_(j i)$。构造图 $G(P)$ 时，先将根与各分支的父点 $u_i$ 相连，再把 $u_i$ 与本支的全部叶点 $(i,a)$ 相连。最后，对每对不同分支加入下列匹配。],[Let $I$ index $k>=2$ branches and let $A$ contain $n=k-1$ labels. For distinct $i,j in I$, prescribe a permutation $P_(i j)$ of $A$ with inverse $P_(j i)$. To form $G(P)$, join the root to each parent $u_i$, then join $u_i$ to its leaves $(i,a)$. Add the following matching for each pair of branches.])
$ (i,a) tilde.op (j,P_(i j)(a)) quad (a in A). $
#b([记 $[C]$ 为条件 $C$ 成立时等于一、否则等于零的指示数。对 $i!=j$ 定义],[Write $[C]$ for the indicator of a condition $C$. For $i!=j$ put])
$ T_(i j)(a,b) = [P_(i j)(a)=b] + sum_(t in I without {i,j}) [P_(t j)(P_(i t)(a))=b]. $
#boxy[#b([*定理*　每对分支任选一个方向 $i arrow.r j$，再任选两个标号 $u,v$。图 $G(P)$ 为直径二摩尔图，当且仅当每个所选方向均满足],[*Theorem*　Choose one direction $i arrow.r j$ per branch pair, and labels $u,v$ for that direction. The graph $G(P)$ is a diameter-two Moore graph exactly when every chosen direction satisfies])
$ T_(i j)(a,b)=1 quad (a!=u, b!=v). $]
#note(b([各对分支的选择彼此独立。以下给出完整证明，检验不要求置换属于特定子群。],[Choices are independent across pairs. The test imposes no subgroup restriction on the permutations.]))
#pagebreak()
#set text(size:b(14.3pt,14.6pt))
#set par(leading:b(1.04em,0.93em))
#top([1],[从局部可达性到摩尔图],[From local coverage to a Moore graph])
#b([逆置换条件保证从任一端描述同一条匹配边都会得到一致的结果。根的度为 $k$，父点有一个根邻点和 $k-1$ 个叶邻点。叶点有一个父邻点，在其余每个分支中又各有一个邻点。故这张简单无向图是 $k$ 正则的，共有],[The inverse rule makes the two descriptions of each matching edge agree. The root has degree $k$. A parent sees the root and $k-1$ leaves. A leaf sees its parent and one leaf in each other branch. Thus this simple undirected graph is $k$-regular, with])
$ 1+k+k(k-1)=k^2+1 $
#b([个顶点。以下各类异点对无需对置换施加任何额外条件，就能在两步以内连通。],[vertices. The following pairs already lie within two steps, without further conditions on the permutations.])
#tab((1.15fr,1.65fr),b([点对],[Pair]),b([路线],[Route]),b([根与任意其他点],[Root and another vertex]),b([沿树边走一步或两步],[One or two tree edges]),b([不同的父点],[Two parents]),b([经根相连],[Via the root]),b([同支的两个叶点],[Two leaves in one branch]),b([经共同父点相连],[Via their parent]),b([父点与叶点],[Parent and leaf]),b([同支直接相连，异支经匹配边相连],[Direct, or via a matched leaf]))
#b([不同分支的叶点没有共同父点，也不与根相邻。它们之间若有两步路线，中间点只能是第三个分支的叶点。每个中间分支至多给出一条路线，故上页的 $T_(i j)$ 恰好计入了所有一步和两步路线。],[Leaves in different branches have no common parent and do not meet the root. Every two-step route between them passes through a leaf of a third branch. Each intervening branch contributes at most one such route. Hence $T_(i j)$ counts all one- and two-step routes exactly.])
#boxy[#b([每个起点发出 $k$ 条一步路线和 $k(k-1)$ 条不立即折返的两步路线。总数等于其他顶点数。因此全覆盖即唯一覆盖。结合上表，所有分支对的计数表处处为正就等价于摩尔图条件。],[Each source offers $k$ one-step routes and $k(k-1)$ nonreturning two-step routes. Their total equals the number of other vertices, so coverage forces uniqueness. Thus positivity of all pair tables is equivalent to the Moore condition.])]
#b([由于 $k^2>k$，每点都有非邻点，故达到全覆盖时直径恰为二。反向也成立，任何直径二的候选图必须使所有表项为正。],[As $k^2>k$, each vertex has a nonneighbor. Thus coverage yields diameter exactly two. Conversely, diameter two forces every table entry to be positive.])
#pagebreak()
#top([2],[怎样省去一行和一列],[Why a row and a column may be dropped])
#b([固定一对分支。表 $T$ 是 $n$ 张置换矩阵的和，其中一张来自直达边，其余 $k-2$ 张来自经过第三个分支的置换复合。每张置换矩阵每行每列各有一个一，故],[Fix two branches. Their table $T$ is the sum of $n$ permutation matrices. One comes from the direct matching and the other $k-2$ from compositions through a third branch. Each matrix has a single one per row and column. Therefore])
$ sum_(b in A) T(a,b) = n, quad sum_(a in A) T(a,b) = n. $
#b([若整张表处处为正，由行和可知各项皆为一。反过来，假设保留下来的 $(n-1) times (n-1)$ 子表全为一。对每个保留行，缺少的元素等于 $n-(n-1)=1$。补完这些行后，每一列只差一个元素，由列和同样可知它等于一。逆向路线逐条反转得到转置表，故每对分支只需检查一个方向。定理得证。],[A positive table has only ones by the row sums. Conversely, suppose the retained $(n-1) times (n-1)$ subtable is all ones. In each retained row the missing entry is $n-(n-1)=1$. Each column now lacks just one entry, also one by its sum. Reversing routes transposes the table, so one direction per pair suffices. This proves the theorem.])
#sub([为何不能仅要求子表为正],[Why positivity of the subtable fails])
#b([取 $k=3$。若三个匹配都是恒等置换，每张表都等于左矩阵。每次删去同一标号的行和列，余下的 2 为正，却有一半跨支叶点对在两步内不可达。若恰有一个匹配为换位，则每张表均为右矩阵。],[For $k=3$, three identity matchings give the left table for every pair. Omitting the same label on both axes leaves a positive 2, yet half the leaf pairs in each table are missed. If one matching alone is a transposition, every table is the right matrix.])
$ mat(2,0;0,2) quad quad mat(1,1;1,1) $
#sub([57 度候选图],[Degree-57 candidates])
#tab((1.45fr,1fr,1fr),b([检验],[Test]),b([每对分支],[Per pair]),b([共 1,596 对],[All 1,596 pairs]),b([完整表],[Full table]),[$56^2$],[5,005,056],b([删去一行一列],[Reduced table]),[$55^2$],[4,827,900])
#note(b([少了 177,156 项等式。这是待检验项数的差额，实际用时还取决于求值方式。],[This removes 177,156 equality tests. Runtime depends on how the entries are evaluated.]))
#pagebreak()
#set text(size:b(14pt,14pt))
#set par(leading:b(1.0em,0.79em))
#top([3],[独立复算与形式化范围],[Cross-checks and formal scope])
#b([程序用同一组置换分别生成邻接表和路线表。在图上检查每个点的度数，并对所有不同顶点检查邻接指示数与公共邻点数之和是否为一。再与删行删列后的检验比较。],[The script builds an adjacency list and route tables separately from the same input. It checks degrees and tests whether adjacency plus the common-neighbor count equals one for each distinct pair. It compares that verdict with the reduced test.])
#tab((1.65fr,1fr,1fr),b([输入],[Input]),b([组数],[Cases]),b([通过],[Accepted]),b([2 度，穷举],[Degree 2, exhaustive]),[1],[1],b([3 度，穷举],[Degree 3, exhaustive]),[8],[4],b([4 度，穷举],[Degree 4, exhaustive]),[46,656],[0],b([7 度，改变根],[Degree 7, rerooted]),[50],[50],b([7 度，单次换位],[Degree 7, one swap]),[315],[0])
#b([前三行按标号枚举，不合并同构图。后两行使用霍夫曼–辛格尔顿图。先轮流以每个顶点为根，再固定一个根，在 21 个匹配中任选一个，交换其中两个像，并同步更新逆置换。两种检验在所有样本上给出相同判断。],[The exhaustive rows count labeled arrays, including isomorphic graphs. For the Hoffman–Singleton graph we try all roots, then fix one root and swap two images in one of 21 matchings, updating the inverse. The tests agree on every input.])
#b([3 度时还可手算。两条可选路线的终点必须不同，等价于绕三个分支走一圈时交换两个标号。因此三个置换中恰有一个或三个是换位，共有四组。],[At degree three the two possible routes must end at different labels. Equivalently, going around the three branches swaps the labels. One or three of the matchings must therefore be transpositions, giving four arrays.])
#sub([Lean 4.19.0],[Lean 4.19.0])
#b([#code[Chart.moore_iff] 核验逆构造及覆盖条件，#code[Chart.oriented_iff] 核验删行删列与方向选择，#code[Chart.degree57] 给出 57 度特例。该条件判别给定的置换族，57 度置换族是否存在仍需另证。],[#code[Chart.moore_iff] verifies the graph construction and the full coverage criterion. #code[Chart.oriented_iff] checks row, column and orientation choices. #code[Chart.degree57] specializes to degree 57. The criterion tests a given family. Its existence at degree 57 remains a separate question.])
#note[#b([分支置换模型已有文献，亦见 #prior("51")。相关构造见],[For the established permutation model see #prior("51") and]) D. H. Smith & R. Montemanni, #link("https://doi.org/10.3390/axioms15050332")[_The Moore Graph of Diameter 2 and Degree 57 via Cyclic Derangements_], Axioms 15 (2026), 332, §4.]
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
