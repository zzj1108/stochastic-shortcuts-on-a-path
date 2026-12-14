#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([40 点路径上的全局回归与单端点移动的临界赔率比],[Global re-entry on the 40-vertex path and the critical odds ratio for moving one endpoint])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第七篇],[STOCHASTIC SHORTCUTS ON A PATH  /  VII])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.14]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(14.1pt,14.1pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(15.8pt,13.8pt),justify:true,spacing:0.72em)
  show math.equation.where(block:true): set block(above:0.85em,below:0.85em)
  let sec(t)=block(above:18pt,below:12pt,text(font:sans,weight:"bold",size:14pt,fill:teal,t))
  let top(t)=block(above:0pt,below:13pt,text(font:sans,weight:"bold",size:19.5pt,fill:navy,hyphenate:false,t))
  let tag(t)=text(font:sans,weight:"bold",fill:teal,t)
  let boxnote(t)=block(width:100%,inset:(x:11pt,y:8pt),fill:rgb("#eef7f6"),stroke:(left:2.3pt+teal),t)
  let small(t)=block(text(size:b(11.1pt,11.3pt),fill:muted,t))
  let tab(cols,..args)=block(width:100%,
    text(size:b(11.2pt,11.7pt),table(columns:cols,align:center+horizon,inset:5.7pt,stroke:none,
    fill:(x,y)=>if y==0 {rgb("#d9eae9")} else if calc.odd(y) {rgb("#f2f6f8")} else {white},..args)))
  [
    #top(title)
    #text(font:sans,size:11.5pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,fill:muted,size:9.2pt)[#b([组合优化 · 概率图模型 · 形式化证明],[Combinatorial optimization · Random networks · Formal proof])]
    #v(7pt)
    #b([在 40 点路径上预设三条捷径。第 VI 篇已知，随着开通概率上升，把一个端点从 14 移到 15 的方案会短暂领先原方案。其间能否有第三个方案超过它们？我们证明，这次短暂的反超恰好对应一段全局最优区间。],[Paper VI found a pairwise reversal on the 40-vertex path. As three shortcuts become more reliable, moving one endpoint from 14 to 15 briefly improves the original layout. Could a third layout beat them both? We prove that the moved layout is globally optimal throughout this short interval.])
    #align(center,image("move.svg",width:96%))
    #small[#b([图 1　两条上弧为共有捷径。下方只选一条，实线对应 C，虚线对应 D。每条捷径长度为 1，顶点从 0 开始编号。],[Fig. 1. Both layouts use the upper arcs. Choose one lower arc, solid for C or dashed for D. Every shortcut has unit length. Vertex numbering starts at zero.])]
    #sec(b([全局回归],[Global re-entry]))
    #b([图 2 比较全部 67,537,210 种合法布局。C 取得最优后，D 在 $9/11<p<5/6$ 严格领先 C。C 在 $p=5/6$ 回归，又在 $p approx 0.858423$ 后永久落败。横轴为开通赔率，每个内部分界点处相邻组合并列。],[Among 67,537,210 legal layouts, C wins, loses to D for $9/11<p<5/6$, returns at $p=5/6$, and eventually loses for good above a final threshold of approximately $0.858423$. Figure 2 uses availability odds. Adjacent profiles tie at each internal boundary.])
    #align(center,image("phases.svg",width:96%))
    #boxnote[#b([我们还给出了两条共有捷径开通概率不同时的反超判据。只需把其中一条的赔率降低不到 0.3%，就能消除这对布局的反超。],[For unequal reliabilities we derive an exact criterion for pairwise reversal. A reduction of less than 0.3% in the odds of one shared shortcut can eliminate the reversal at order 40.])]
  ]
  pagebreak()
  [
    #top(b([1　模型与全局定理],[1   Model and global theorem]))
    #b([路径顶点为 $0, …, n-1$，相邻顶点之间的边始终可用。布局是三个互异的无向点对 $(i,j)$，其中 $0≤i, quad i+1<j<n$。每条捷径独立地以概率 $p in (0,1)$ 开通。每条可用边长度均为 1。目标是使所有无序点对的最短距离总和的期望最小。],[The path has vertices $0, …, n-1$ and permanent unit edges. A layout consists of three distinct unordered pairs $(i,j)$ with $0≤i, quad i+1<j<n$. Each shortcut has unit length and is independently available with probability $p in (0,1)$. Minimize the expected sum of shortest distances over unordered vertex pairs.])

    #b([设 $W(A)$ 是开通集合 $A$ 相对原路径节省的总距离。对一个固定布局，将恰有一条、两条、三条捷径开通时的节省量分别求和，记为 $v=(S,T,U)$。空集节省量为零。按开通集合求期望得],[Let $W(A)$ be the saving relative to the bare path when the available set is $A$. The profile $v=(S,T,U)$ sums savings over subsets of sizes one, two and three, respectively. The empty set saves zero. Conditioning on the available set gives])
    $ G_v (p)=p(1-p)^2 S+p^2(1-p)T+p^3 U. $
    #b([令 $x=p/(1-p)$，$P(x)=x/(1+x)$。除去正因子 $p(1-p)^2$，只需在所有布局中最大化 $F_v (x)=S+T x+U x^2$。],[Write $x=p/(1-p)$ and $P(x)=x/(1+x)$. Dividing by $p(1-p)^2>0$ reduces the problem to maximizing $F_v (x)=S+T x+U x^2$.])
    #tab((0.42fr,2.8fr,1.9fr),
      [#b([代号],[ID])],[#b([代表布局],[Representative])],[$(S,T,U)$],
      [L],[$(5,24),(5,34),(14,34)$],[$(11015,15739,6293)$],
      [C],[$(5,23),(5,34),(14,34)$],[$(10881,15805,6289)$],
      [D],[$(5,23),(5,34),(15,34)$],[$(10746,15862,6283)$],
      [R],[$(4,23),(4,34),(15,34)$],[$(10607,15832,6292)$])
    #sec(b([定理 1　两个布局的全部最优区间],[Theorem 1   Complete winning sets for C and D]))
    $ alpha=(33-sqrt(553))/4, quad delta=(sqrt(4017)-27)/6. $
    #b([当 $n=40$ 时，在整个 $0<p<1$ 内，两者全局最优的概率集合分别为],[For $n=40$, over the entire range $0<p<1$, the sets of probabilities giving global optimality are])
    #boxnote[$ C : [P(alpha),9/11] union [5/6,P(delta)], quad D : [9/11,5/6]. $]
    #b([在 $I=[9/4,25/4]$ 的赔率范围内，最优组合依次为 L、C、D、C、R。除各自的镜像和交界处的并列外，没有其他最优布局。],[On the odds interval $I=[9/4,25/4]$, the winning profiles are L, C, D, C and R in order. The only further winners are their reflections and the ties at transitions.])
  ]
  pagebreak()
  [
    #top(b([2　一次排除整个区间的竞争者],[2   Excluding rivals on a whole interval]))
    #b([仅比较 C 和 D 无法判定回归。第三种布局完全可能在二者相交附近同时压过它们。我们用三个整数不等式，让一次有限核验覆盖连续的区间 $I$。],[Comparing C and D alone does not establish re-entry. A third layout could beat both near a crossing. We use three integer inequalities to certify exclusion throughout the real interval $I$.])
    #sec(b([引理 1　二次多项式的区间上界],[Lemma 1   A quadratic interval certificate]))
    #b([对任意组合 $v=(S,T,U)$，定义三个线性函数],[Define three linear forms on any profile $v=(S,T,U)$.])
    $ H_0=16S+36T+81U, quad H_1=16S+68T+225U, $
    $ H_2=16S+100T+625U. $
    #b([若 $H_i (v)<H_i (C)$ 对三个指标都成立，则 $F_v (x)<F_C (x)$ 在 $I$ 上处处成立。C 的三个值按顺序为],[If $H_i (v)<H_i (C)$ for all three indices, then $F_v (x)<F_C (x)$ everywhere on $I$. For C the three values are])
    $ (1 252 485, quad 2 663 861, quad 5 685 221). $
    #tag(b([证明　],[Proof. ]))
    #b([记 $r=25-4x$，$l=4x-9$，$Delta H_i=H_i (C)-H_i (v)$。展开右侧可逐项验证 Bernstein 恒等式],[Set $r=25-4x$, $l=4x-9$, and $Delta H_i=H_i (C)-H_i (v)$. Expanding the following Bernstein identity verifies it coefficient by coefficient.])
    $ 4096(F_C (x)-F_v (x))=r^2 Delta H_0+2r l Delta H_1+l^2 Delta H_2. $
    #b([在 $I$ 上有 $r,l≥0$ 且 $r+l=16$，所以右侧严格为正，包括两个端点。中间项至关重要。D 在两端都落后于 C，但其中间控制值比 C 大 366。],[On $I$, $r,l≥0$ and $r+l=16$, so the right side is strictly positive even at the endpoints. The middle control matters. D loses to C at both endpoints but its middle control exceeds that of C by 366.])
    #tab((0.6fr,1fr,1fr,1fr),
      [#b([代号],[ID])],[$H_0 (v)-H_0 (C)$],[$H_1 (v)-H_1 (C)$],[$H_2 (v)-H_2 (C)$],
      [L],[$+92$],[$-1444$],[$-1956$],
      [D],[$-594$],[$+366$],[$-210$],
      [R],[$-3169$],[$-1873$],[$+191$])
    #sec(b([如何为一组布局作证],[Certifying many layouts at once]))
    #b([所有系数均为正。若一组布局的三个分量分别有共同上界 $S^+,T^+,U^+$，只要这个上界向量通过三项严格检验，整组便可排除。各分量上界可以来自不同布局。未通过时继续分组，直到单个布局。],[All coefficients are positive. Given componentwise upper bounds $S^+,T^+,U^+$ for a group of layouts, test that vector once. If it passes, the entire group loses. The three bounds need not come from the same layout. Subdivide inconclusive groups down to individual layouts if needed.])
    #boxnote[#b([严格不等式只提供充分条件。未被排除的布局必须单独比较，不能直接视为最优。],[The strict inequalities suffice for exclusion. Surviving layouts still require exact comparison.])]
  ]
  pagebreak()
  [
    #top(b([3　从图距离到分组上界],[3   From distances to group bounds]))
    #sec(b([引理 2　加边和端点放宽],[Lemma 2   Edge insertion and endpoint relaxation]))
    #b([令 $D$ 为当前的最短距离矩阵，加入单位边 $(u,v)$。若最短路使用新边，正边长保证存在一条不重复顶点的最短路，因此新边至多出现一次。按不用新边或沿两个方向之一通过它分类，得到],[Let $D$ be the current distance matrix and insert the unit edge $(u,v)$. Positive lengths allow a shortest path with no repeated vertices, so it uses the new edge at most once. Splitting by nonuse or by the direction of traversal gives])
    $ D'_(i j)=min{ D_(i j), D_(i u)+1+D_(v j), D_(i v)+1+D_(u j) }. $
    #b([每项都由一条可行走法实现。反过来，分割最短路所得的两段只能长于或等于原图的相应距离，所以等式成立。初始矩阵为 $D_(i j)=abs(i-j)$。],[Each term comes from a walk. Conversely, the two old segments of a shortest path are at least as long as the corresponding old distances. This proves the identity, starting from $D_(i j)=abs(i-j)$.])

    #b([设当前已知逐项下界 $M≤D$，而 $u in A$、$v in B$。记 $m(i,A)=min_(a in A) M_(i a)$。对称矩阵的下界更新为],[Suppose a symmetric lower bound $M≤D$ holds entrywise and $u in A$, $v in B$. Write $m(i,A)=min_(a in A) M_(i a)$. Update the bound by])
    $ M'_(i j)=min{ M_(i j), m(i,A)+1+m(j,B), m(i,B)+1+m(j,A) }. $
    #b([每项都不超过对应的精确项。由归纳法，这一结论在连续加入多条捷径后依然成立，哪怕取到最小值的端点因点对而异。每个开通集合都按同一顺序处理，最后从原路径总距离中减去距离下界之和，即得节省量上界。分别相加便得到引理 1 所需的三个分量。],[Each term is bounded above by its exact counterpart. Induction therefore preserves the lower bound through successive insertions, even when the minimizing endpoints depend on the vertex pair. Process each available subset in the given order. Subtracting the sum of the bounds from the original path cost gives an upper bound on savings. Summing these bounds by subset size yields the three components for Lemma 1.])
    #boxnote[#b([距离下界的初值是原路径距离。最小值更新使它始终不增、非负、对称且对角为零。每个端点区间只含一个点时，放宽公式就与精确加边完全相同。],[Initialize the bound with bare-path distances. The update never increases an entry, and preserves nonnegativity, symmetry and the zero diagonal. With singleton endpoint sets it coincides with exact insertion.])]
    #sec(b([整数实现为何精确],[Exact integer implementation]))
    #b([把矩阵按行写成以 $2^15$ 为底的整数。每个距离至多 39，新边候选项至多 79，足以用预留高位逐项比较。模 $2^15-1$ 可取出数位之和。因为矩阵非负且逐项不超过原路径，所有有序点对距离之和至多 $40(40^2-1)/3=21320<32767$，不会绕回。矩阵对称且对角为零，故总和除以 2 即得无序点对的值。],[Encode the matrix in row order in base $2^15$. Distances are at most 39 and insertion candidates at most 79, so a reserved high bit permits entrywise comparison. Reduction modulo $2^15-1$ sums the digits. Nonnegative entries never exceed bare-path distances, so the ordered sum is at most $40(40^2-1)/3=21320<32767$. No wrap occurs. Symmetry and a zero diagonal justify division by two.])
  ]
  pagebreak()
  [
    #top(b([4　穷尽所有合法布局],[4   Covering every legal layout]))
    #b([在 40 个顶点上，去掉原有的 39 条路径边，剩下 $binom(40,2)-39=741$ 条候选捷径。选三条共有 $binom(741,3)=67 537 210$ 种布局。下列步骤给出可复查的有限证明。],[Removing the 39 path edges leaves $binom(40,2)-39=741$ candidate shortcuts. There are $binom(741,3)=67 537 210$ layouts. The following steps describe the finite certificate.])
    #sec(b([归一化与覆盖],[Normalization and coverage]))
    #b([把端点 $i$ 分到编号 $b(i)=floor(i/4)$ 的四点块。反射 $i mapsto 39-i$ 将块号变为 $9-b(i)$。六个端点的块号和 $s$ 变为 $54-s$，故只需保留 $s≤27$ 的一侧。按 $(b(i),b(j),i,j)$ 对三条边排序。反射是点对的双射，重排不改变相应开通集合的图，所以这两个操作都保持组合不变。],[Assign endpoint $i$ to block $b(i)=floor(i/4)$. Reflection $i mapsto 39-i$ changes $b(i)$ to $9-b(i)$ and the sum $s$ of the six block indices to $54-s$. Keep the side $s≤27$. Sort edges by $(b(i),b(j),i,j)$. Reflection bijects vertex pairs. Reordering preserves the graph of each corresponding available subset. Both operations preserve the profile.])

    #b([枚举三个非降的块对，每对第一项不大于第二项，允许块对重复。每个节点先做引理 1 的检验。失败时，同时对三条边的同一侧端点区间二等分，访问全部八种组合。每条边的两个端点范围依次为],[Enumerate nondecreasing triples of block pairs with the first index in each pair at most the second. Allow repeated pairs. Test Lemma 1 at each node. On failure, bisect the same endpoint range on all three edges and visit all eight combinations. The endpoint sizes for each edge follow])
    $ 4 times 4 arrow.r 2 times 4 arrow.r 2 times 2 arrow.r 1 times 2 arrow.r 1 times 1. $
    #b([在单点层仍未通过时，检查有序三元组是否在例外表内。915 项内核检查覆盖了所有根节点。允许的五个三元组是第 2 页的四行和 L 的镜像 $((5,25),(5,34),(15,34))$。L 和它的镜像都满足 $s=27$。],[At an inconclusive singleton, check the ordered triple against the exception list. The 915 kernel checks cover every root. The five allowed triples are the four rows on page 2 and the reflection of L, $((5,25),(5,34),(15,34))$. Both orientations of L have $s=27$.])
    #sec(b([有限证明的复核方式],[Inspecting the certificate]))
    #b([核验时先对每个块对 $(u,v)$ 赋键值 $10u+v$。固定前两个键后，第三键从不小于第二键的合法键中依次取值，并检验块号和的限制。文件 #raw("Batch.lean") 将各段按实际起止位置拼接，覆盖原始列表。若删除一段，余下各段便不能直接证明原来的全称命题。],[Encode a block pair $(u,v)$ by $10u+v$. Given two keys, scan the admissible third keys starting at the second key and enforce the block sum constraint. The file #raw("Batch.lean") joins the certified slices by their offsets to recover the full list. A collection of isolated passing tests would leave this coverage step open.])
    #boxnote[#b([因此在 $I$ 内，除四个代表及其镜像以外的每一种合法布局都严格输给 C。用广度优先搜索独立枚举全部布局，得到相同的八个例外。这次复算不参与 Lean 证明。],[Hence throughout $I$ every legal layout except the four representatives and their reflections loses strictly to C. A separate exhaustive breadth-first search found the same eight exceptions. The Lean proof is independent of that audit.])]
  ]
  pagebreak()
  [
    #top(b([5　回归区间的精确边界],[5   Exact boundaries of re-entry]))
    #tag(b([定理 1 的证明　],[Proof of Theorem 1. ]))
    #b([由第 2 页的组合表直接相减，得],[Subtract the profiles on page 2 to obtain])
    $ F_C-F_L &= -134+66x-4x^2=(x-alpha)(66-4(x+alpha)), \
      F_C-F_R &= 274-27x-3x^2=(delta-x)(27+3(x+delta)), \
      F_C-F_D &=135-57x+6x^2=3(2x-9)(x-5). $
    #b([由根式可知 $9/4<alpha<5/2$ 且 $6<delta<25/4$。在 $I$ 上，前两行分解式的第二因子都严格为正。因此当 $x<alpha$ 时 L 领先 C，而 C 领先 D 和 R。当 $x>delta$ 时 R 领先 C，而 C 领先 L 和 D。两根之间只用比较 C 和 D，在根处保留并列。],[The radicals give $9/4<alpha<5/2$ and $6<delta<25/4$. The second factors in the first two lines are positive on $I$. Below $alpha$ in this interval, L beats C, which beats D and R. Above $delta$, R beats C, which beats L and D. Between the roots only C and D need comparison. Keep ties at the boundaries.])
    #align(center,image("gap.svg",width:83%))
    #small[#b([图 3　中间两次切换的局部放大。纵轴为归一化差值，最低点为 $(19/4,-3/8)$，此时 $p=19/23$。],[Fig. 3. The two central switches. The normalized gap has minimum $-3/8$ at $x=19/4$, corresponding to $p=19/23$.])]
    #b([在整个 $x>0$ 上，D 只有在 $9/2≤x≤5$ 才不输给 C。C 在 $0<x<alpha$ 时输给 L，在 $x>delta$ 时输给 R。因此无须确定 $I$ 以外的全部优胜者，就能断定 C 和 D 在那里均不可能最优。代回 $p=P(x)$ 即得定理。],[For all $x>0$, D can match or beat C only on $9/2≤x≤5$. C loses to L for $0<x<alpha$ and to R for $x>delta$. This rules out both C and D outside $I$ without determining every other winner there. Substitution of $p=P(x)$ proves the theorem.])
    #sec(b([回到期望距离],[Returning to expected distances]))
    #b([代入 $x=p/(1-p)$，期望节省量之差为 $G_C-G_D=3p(11p-9)(6p-5)$。在 $p=19/23$ 时 D 比 C 多节省 $114/12167$ 个距离单位。如此小的差值也足以改变全局最优布局。],[Substituting $x=p/(1-p)$ gives $G_C-G_D=3p(11p-9)(6p-5)$. At $p=19/23$ the additional expected saving from choosing D is only $114/12167$ distance units. Even this small gap changes the global optimum.])
    #boxnote[#b([概率区间宽度为 $5/6-9/11=1/66$。在 $p=4/5,19/23,17/20,7/8$ 四处，C 依次最优、落败、回归、落败。],[The probability gap has width $5/6-9/11=1/66$. At $p=4/5,19/23,17/20,7/8$ in order, C wins, loses, returns and loses again.])]
  ]
  pagebreak()
  [
    #top(b([6　三个规模为何都出现反超],[6   What drives the three reversals?]))
    #b([第 IV、VI 篇和定理 1 的回归布局都有相同的几何形式。取 $z=n-1-i$，固定 $f=(i,j)$ 和 $g=(i,z)$。比较原捷径 $h=(k,z)$ 和移动后的 $h'=(k+1,z)$。三条捷径独立，$f,g$ 的开通概率分别为 $p,q in (0,1)$，两种方案中可移动捷径的开通概率同为 $r in (0,1]$。],[The returning layouts of Papers IV and VI and Theorem 1 have the same geometry. Put $z=n-1-i$ and keep $f=(i,j)$ and $g=(i,z)$ fixed. Compare $h=(k,z)$ with $h'=(k+1,z)$. Availability is independent. Use probabilities $p,q in (0,1)$ for $f,g$ and the same $r in (0,1]$ for the movable edge in both layouts.])
    #sec(b([只需四个状态],[Four states suffice]))
    #b([可移动捷径关闭时两方案完全相同。它开通时，对 $A subset.eq {f,g}$ 记 $Delta_A=W(A union {h})-W(A union {h'})$。用第 4 页的精确加边公式计算，得到],[The layouts agree whenever the movable edge is unavailable. When it is available, define $Delta_A=W(A union {h})-W(A union {h'})$ for $A subset.eq {f,g}$. The exact update on page 4 gives])
    #tab((0.5fr,1.2fr,0.9fr,0.8fr,0.8fr,0.8fr),
      [$n$],[$(i,j,k)$],[$emptyset$],[$ {f} $],[$ {g} $],[$ {f,g} $],
      [18],[$(2,10,6)$],[$24$],[$3$],[$-19$],[$2$],
      [26],[$(3,15,9)$],[$51$],[$5$],[$-39$],[$3$],
      [40],[$(5,23,14)$],[$135$],[$9$],[$-66$],[$6$])
    #b([只有 $g$ 开通而 $f$ 关闭时，移动才增加节省量。将四列写成 $(a,b,-c,d)$，其中各参数为正。设 $x=p/(1-p)$，$y=q/(1-q)$。原布局相对移动布局的期望节省量之差为],[Only the state with $g$ available and $f$ absent favors the move. Write the four columns as $(a,b,-c,d)$ with positive parameters. Set $x=p/(1-p)$ and $y=q/(1-q)$. The original layout's expected saving minus that after the move is])
    $ r(1-p)(1-q) Q(x,y), quad Q(x,y)=a+b x-c y+d x y. $
    #b([将四个状态分别乘以其独立开通概率后相加即得。前因子为正，故 $r$ 不影响胜负。整理 $Q<0$，得到移动方案严格占优的充要条件],[Weighting the four states by their product probabilities gives this formula. The positive prefactor makes the comparison independent of $r$. Rearranging $Q<0$ shows that the move wins exactly when])
    #boxnote[$ d x<c quad #b([且],[and]) quad y>(a+b x)/(c-d x). $]
    #b([边界随 $x$ 严格递增。对 $x_1<x_2<c/d$，交叉相乘后，差的分子是 $(a d+b c)(x_2-x_1)>0$。],[The boundary increases strictly. For $x_1<x_2<c/d$, cross multiplication gives the positive numerator $(a d+b c)(x_2-x_1)$.])
  ]
  pagebreak()
  [
    #top(b([7　临界赔率比],[7   The critical odds ratio]))
    #b([固定 $lambda=y/x>0$，让 $x$ 遍历正半轴。这时 $q=(lambda p)/(1-p+lambda p)$。只有 $lambda=1$ 时，两条共有捷径才有相同的开通概率。],[Fix $lambda=y/x>0$ and vary $x$ over the positive axis. Then $q=(lambda p)/(1-p+lambda p)$. Equal availability of the two shared shortcuts corresponds to $lambda=1$.])
    #sec(b([定理 2　反超的充要条件],[Theorem 2   Exact criterion for reversal]))
    #b([设四个条件差为 $(a,b,-c,d)$ 且 $a,b,c,d>0$。存在一个非空开区间使移动方案严格占优，当且仅当],[Suppose the conditional differences are $(a,b,-c,d)$ with $a,b,c,d>0$. The moved layout wins on a nonempty open interval if and only if])
    #boxnote[$ lambda>lambda_∗ = ((sqrt(a d)+sqrt(a d+b c))/c)^2. $]
    #tag(b([证明　],[Proof. ]))
    #b([沿 $y=lambda x$，记 $m=lambda c-b$。比较式成为 $a-m x+lambda d x^2$。若 $m≤0$，对所有正 $x$ 它都严格为正。若 $m>0$，则正半轴上的最小值由配方给出。],[Along $y=lambda x$ put $m=lambda c-b$. The comparison reduces to $a-m x+lambda d x^2$. If $m≤0$ it is positive for every positive $x$. If $m>0$, completing the square gives the minimum on the positive axis.])
    $ 4 lambda d Q(x,lambda x)=(2 lambda d x-m)^2+4 lambda d a-m^2. $
    #b([因此反超等价于 $m>0$ 且 $m^2>4 lambda d a$。令 $s=sqrt(lambda)$，合并两式得 $c s^2-2sqrt(a d)s-b>0$。这个二次式只有一个正根 $(sqrt(a d)+sqrt(a d+b c))/c$。平方即得结论。],[Thus reversal occurs exactly when $m>0$ and $m^2>4 lambda d a$. With $s=sqrt(lambda)$ these inequalities reduce to $c s^2-2sqrt(a d)s-b>0$. Its only positive root is $(sqrt(a d)+sqrt(a d+b c))/c$. Squaring gives the result.])
    #b([在临界比值处只有一个正切点。高于临界值时，移动方案恰在以下两根之间严格领先，在两侧均落败。],[At equality the curves touch once. Above the cutoff the moved layout wins strictly between the two roots below and loses on both sides.])
    $ x_±=(m±sqrt(m^2-4 lambda d a))/(2 lambda d). $
    #b([两根都是正数，因为根之积为 $a/(lambda d)>0$，根之和为 $m/(lambda d)>0$。赔率轴上的落败区间宽度为 $sqrt(m^2-4 lambda d a)/(lambda d)$，在临界值处收缩到零。],[Both roots are positive since their product is $a/(lambda d)>0$ and their sum is $m/(lambda d)>0$. The width in odds, $sqrt(m^2-4 lambda d a)/(lambda d)$, shrinks to zero at the cutoff.])
    #sec(b([为何 40 点更敏感],[Why order 40 is sensitive]))
    #b([在等赔率下，三个规模的判别式依次为 64、544、9。对 40 点，将有理数代入上述判据，得到 $0.99789465<lambda_∗<0.99789466$。从相同赔率出发，令 $g$ 的赔率比 $f$ 低 0.2% 时仍有反超，低 0.3% 时反超消失。],[At equal odds the three discriminants are 64, 544 and 9. Rational substitution gives $0.99789465<lambda_∗<0.99789466$ at order 40. Reducing the odds of $g$ by 0.2% relative to $f$ preserves reversal. A reduction of 0.3% eliminates it.])
  ]
  pagebreak()
  [
    #top(b([8　结论范围与复现],[8   Scope and reproducibility]))
    #tab((0.5fr,1fr,1.28fr,1.28fr),
      [$n$],[$lambda_∗$ #b([约值],[approx.])],[$lambda=0.997$],[$lambda=0.998$],
      [18],[0.81713550],[#b([有反超],[Reversal])],[#b([有反超],[Reversal])],
      [26],[0.63280291],[#b([有反超],[Reversal])],[#b([有反超],[Reversal])],
      [40],[0.99789465],[#b([无反超],[No reversal])],[#b([有反超],[Reversal])])
    #b([表中表示是否存在使移动方案严格占优的正赔率。定理 2 只比较指定的两种方案。等概率下第 2 页的全局结论依赖对所有布局的覆盖。三个实例还无法推出有无穷多个路径规模发生全局回归。],[The table asks whether some positive odds favor the move. Theorem 2 compares the specified pair. Global optimality under equal availability on page 2 depends on covering all layouts. The three examples leave open whether global re-entry occurs at infinitely many orders.])
    #sec(b([可执行证明与独立复算],[Executable proofs and independent audit]))
    #tab((1fr,2.1fr),
      [#b([内容],[Result])],[#b([文件与主要声明],[File and declaration])],
      [#b([图距离],[Distances])],[#raw("GraphModel · graph_exact, packed_score")],
      [#b([分组与覆盖],[Groups and coverage])],[#raw("BoxProof · encloses, Normalize · outside")],
      [#b([全局相图],[Global diagram])],[#raw("Windows · windows, Diagram · diagram")],
      [#b([四种状态],[Four states])],[#raw("States · order18, order26, order40")],
      [#b([临界值],[Thresholds])],[#raw("Tilt · cutoff, FortyMain · three_cutoffs")],
      [#b([精确界与回归],[Bounds and return])],[#raw("FortyMain · narrow, sensitivity, global_return")])
    #b([Lean 4.19.0 已核验 113 个模块，30 项公理依赖报告只列标准公理。开通概率权重以有限状态求和定义。C++ 用广度优先搜索复算全部布局，Python 用 Floyd–Warshall 算法复核候选与条件差。复现命令见随附说明。],[Lean 4.19.0 checked 113 modules. The 30 axiom reports list only standard axioms. Availability weights are defined by finite sums. C++ audits all layouts by breadth-first search. Python checks the candidates and conditional differences by Floyd–Warshall. The README gives the commands.])
    #sec(b([前作与说明],[Earlier work and disclosure]))
    #small[
      Z. Zhang. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/d45a9ff39c50a06d62e44919c86780c0141d0d7d/phase")[#tag[Paper IV]]. #emph[Phase transitions and re-entry of optimal layouts for three stochastic shortcuts on a path]. Working manuscript, 2026.

      Z. Zhang. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/03904769a8707e303813d73061dc2ba81146f7e9/global")[#tag[Paper VI]]. #emph[Optimal re-entry on the 26-vertex path and an exact sampling test for three stochastic shortcuts]. Working manuscript, 2026.

      #b([作者发起并指导本项目。ChatGPT 协助推导、证明、形式化、计算、制图和双语写作。本文未经同行评审，不主张优先权。],[The author initiated and directed the project. ChatGPT assisted with derivations, proofs, formalization, computation, figures and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.])
    ]
  ]

}
