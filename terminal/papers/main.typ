#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([高开通概率下三条随机捷径的#linebreak()回归与切换上界],[High-probability re-entry and switch bounds for three stochastic shortcuts])
  set document(title:if zh {"高开通概率下三条随机捷径的回归与切换上界"} else {"High-probability re-entry and switch bounds for three stochastic shortcuts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXI  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 17 日],[WORKING MANUSCRIPT   /   17 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(13.7pt,14.1pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(.89em,.67em),justify:true,spacing:.9em)
  show math.equation.where(block:true): set block(above:.88em,below:.88em)
  let sub(c,e)=block(above:13pt,below:6pt,inset:(top:6pt,bottom:4pt),sans(b(c,e),sz:13.5pt))
  let top(i,c,e) = block(above:0pt,below:14pt, [#sans(i,sz:17pt)#h(12pt)#sans(b(c,e),sz:18pt,color:deep)])
  let boxy(it)=block(width:100%,fill:rgb("#edf6f5"),stroke:(left:2.4pt+teal),inset:(x:12pt,y:10pt),above:12pt,below:12pt,it)
  let tab(n,..items) = block(width:100%,above:12pt,below:12pt,{
    set text(size:b(11.25pt,12pt))
    table(columns:n,inset:6pt,align:center+horizon,stroke:(x,y)=>(bottom:.45pt+linecol),fill:(x,y)=>if y==0 {rgb("#e1f0ee")},..items)
  })
  let note(body)=block(above:7pt,below:10pt,inset:(top:7pt),text(size:b(10.8pt,11.4pt),fill:teal,body))
  let ref(num,label)=link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-"+num+"-v1",text(fill:teal,label))
  [
  #sans(b([组合数学  /  随机图优化  ·  第 21 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION     ·     PAPER 21]),sz:10pt)
  #v(11pt)
  #block(width:100%,{set par(justify:false,leading:.36em); sans(title,sz:b(25pt,26pt),color:deep)})
  #v(4pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #v(8pt)
  #sub([摘要],[Abstract])
  #b([一条路径上有三条独立随机开通的捷径。如果一个布局先最优、随后落败、最终又最优，第一次观测到它领先时，开通概率最高能有多大？我们把三种开通数量对应的距离节省量写成整数二次式，利用路径上单条捷径的分层计数，限制回归能从多高的概率开始。],[Place three independently available shortcuts on a path. A layout can be optimal, lose, then become optimal again. How late can the first of these observations occur? We bound its opening probability by combining integer quadratic comparisons with a count of the pairs that benefit from a single shortcut.])
  #boxy[
    #b([设 $n$ 为顶点数，$0<p<q<r<1$ 为依次观测到胜、负、胜的三个概率，令 $x=p/(1-p)$。两次胜出均允许并列。],[Write $n$ for the path order and $0<p<q<r<1$ for the observations in time order. Put $x=p/(1-p)$. The wins at $p$ and $r$ may be ties.])
    $ x^2 < M_n := (n(n-1)(2n-1))/8. $
    #b([若在 $q$ 处胜过它的对手只把一个端点移动一格，则],[If a rival beating it at $q$ differs by one step of one endpoint, then])
    $ p <= 1 - 1/floor(n/2), quad p>=1/2 ==> r-p >= 1/(n-1)^2. $
    #b([后一条件仅用于间隔下界。],[Only the width bound requires the half-probability condition.])
  ]
  #b([我们在 $n=5L+16$ 个顶点上构造相邻布局，证明两两比较中的起始赔率可以达到线性量级，概率间隔可以缩至 $n^(-2)$ 量级。第三种布局在所有正的有限赔率下都胜过这两者。因此，这个例子也说明了从两两反超推断全局回归的困难。],[An explicit family on $5L+16$ vertices attains linear starting odds and a probability span of order $n^(-2)$ in pairwise comparisons. A third layout always beats both. This gives matching orders for the two local bounds while identifying the obstruction to a global example.])

  #b([另有两个结论。在 $x>=n^(3/2)/2$ 的区间内，严格领先的不同得分三元组最多切换 $3n^(5/2)$ 次。在单调整数收益表模型中，允许回归的最晚起始赔率可精确求出。],[Two further results bound changes of the strict leading profile by $3n^(5/2)$ for $x>=n^(3/2)/2$ and determine the exact latest starting odds for monotone integer payoff tables.])
  #note(b([关键词　路径图，最短路，随机捷径，整数二次式，Lean 4],[Keywords  ·  Path graph, shortest paths, stochastic shortcuts, integer quadratics, Lean 4]))
  #pagebreak()
  #top("01",[将回归写成一个二次不等式],[A quadratic test for re-entry])
  #b([路径顶点为 $0, dots, n-1$，$n>=4$。每条原边始终存在。布局由三条不同的无向非边组成，允许共用端点。所有边长度为 1。每条捷径独立地以同一概率开通。目标是使无序顶点对的期望距离总和最小。],[Take vertices $0, dots, n-1$ with $n>=4$ and permanent path edges. Choose three distinct undirected nonedges, allowing shared endpoints. Every edge has length one. Each shortcut opens independently with the same probability. We minimize the expected sum of distances over unordered vertex pairs.])

  #b([对开通集合 $F$，记 $D(F)=sum_(i<j)(j-i-d_F(i,j))$。在恰开通一条、两条、三条的情形下分别累加 $D(F)$，得到布局的得分三元组 $v=(S_v,T_v,U_v)$。期望节省量为],[For the open set $F$ put $D(F)=sum_(i<j)(j-i-d_F(i,j))$. Summing $D(F)$ separately over sets of sizes one, two and three gives the profile $v=(S_v,T_v,U_v)$. Its expected saving is])
  $ G_v(p) = p(1-p)^2 S_v + p^2(1-p) T_v + p^3 U_v. $
  #b([在 $0<p<1$ 时除以 $p(1-p)^2$，就得到可直接比较的得分 $Q_v(x)=S_v+T_v x+U_v x^2$，其中 $x=p/(1-p)$ 随 $p$ 严格递增。相同的三元组始终并列，计数时合并。],[For $0<p<1$ divide by $p(1-p)^2$. We can maximize $Q_v(x)=S_v+T_v x+U_v x^2$ at increasing odds $x=p/(1-p)$. Layouts with the same profile tie everywhere and count as one profile.])
  #sub([回归的见证者],[A witness to a return])
  #b([若 $v$ 在赔率 $0<x<y<z$ 的两端均为全局最优，在中间失去最优性，取任一在 $y$ 处胜过它的 $w$。以下条件也定义了两两比较中的回归。],[Suppose $v$ is optimal at the outer two of $0<x<y<z$ and loses optimality in the middle. Choose any $w$ beating it there. The following signs also define a pairwise return.])
  $ f(t) := Q_v(t)-Q_w(t)=A-B t+C t^2, quad f(x)>=0>f(y), quad f(z)>=0, $
  $ A=S_v-S_w, quad B=T_w-T_v, quad C=U_v-U_w. $
  #b([从负斜率的割线到正斜率的割线可知 $C>0$，由整数性 $C>=1$。在 $x$ 处导数严格为负，故对 $t<=x$，有 $B-2C t>0$ 和 $f(t)>=0$，若 $t<x$ 则 $f(t)>0$。特别地 $A>C x^2>=x^2$。],[The successive secant slopes are negative and positive, so $C>0$ and hence $C>=1$ by integrality. The derivative at $x$ is negative. For $t<=x$ we have $B-2C t>0$ and $f(t)>=0$, strictly for $t<x$. In particular $A>C x^2>=x^2$.])
  #boxy[
    #b([对整数 $0<=k<=x$，写 $a=f(k)$、$b=B-2C k$。则 $a>=0,b>=1$，从而 $A=a+b k+C k^2>=k(k+1)$。若 $k<x$，则 $a>=1$，且 $b>=3$。否则 $f(k+u)>= (u-1)^2$ 对 $u=y-k>0$ 成立，与落败矛盾。因此],[For integer $0<=k<=x$ set $a=f(k)$ and $b=B-2C k$. Then $a>=0,b>=1$, so $A=a+b k+C k^2>=k(k+1)$. If $k<x$, then $a>=1$ and $b>=3$, since $b<=2$ would imply $f(k+u)>=(u-1)^2$ at $u=y-k>0$. Thus])
    $ k<x quad ==> quad A>=k^2+3k+1. $
  ]
  
  #sub([为何最后一次观测要早于 1],[Why exclude a final tie at probability one?])
  #b([在第 5 节的单调表模型中，对任意正整数 $k$，取两表的单项收益分别为 $(k,0,0)$ 和 $(0,0,0)$，按 $12,13,23$ 排列的双项收益为 $(k,k,0)$ 和 $(k,k,1)$，全集收益均为 $k+1$。差为 $k-t$，故在赔率 $k$ 打平，在 $k+1$ 落败，在概率 1 又打平。],[In the monotone table model of §5 take singleton values $(k,0,0)$ and $(0,0,0)$, pair values $(k,k,0)$ and $(k,k,1)$ in order $12,13,23$, and both full values $k+1$, for any positive integer $k$. The gap $k-t$ ties at odds $k$, loses at $k+1$, and the original gains tie at probability one.])
  #pagebreak()
  #top("02",[一条捷径能影响多少点对？],[How many pairs can a shortcut help?])
  #boxy[
  #b([*定理 1*　任意回归都满足 $x^2<M_n=n(n-1)(2n-1)/8$。若非负整数 $k$ 满足 $k^2+3k+1>M_n$，则 $x<=k$。因此在赔率 $[sqrt(M_n), infinity)$ 内，每个布局取得最优的集合都是区间，允许为空或单点。],[*Theorem 1.* Every return satisfies $x^2<M_n=n(n-1)(2n-1)/8$. If a nonnegative integer $k$ satisfies $k^2+3k+1>M_n$, then $x<=k$. On $[sqrt(M_n),infinity)$ each profile's winning set is an interval, possibly empty or a singleton.])
  ]
  #sub([证明　按节省的距离分层],[Proof by counting levels of saving])
  #b([固定捷径 $(a,b)$，$a+1<b$。设 $N_h$ 表示仅开通该捷径时节省超过整数 $h>=0$ 的点对 $i<j$ 的个数。最短路至多使用捷径一次。反向通过它的长度至少为 $j-i+b-a+1$，所以只有正向有用。],[Fix $(a,b)$ with $a+1<b$. Let $N_h$ count pairs $i<j$ saving more than an integer $h>=0$ with this shortcut alone. A shortest path uses the edge at most once. Taking it backwards costs at least $j-i+b-a+1$, so any improvement uses the forward direction.])
  $ abs(i-a)+1+abs(j-b)<=j-i-h-1. $
  #b([用 $i-a,b-j$ 下界两个绝对值，再用 $a-i,j-b$ 下界这两项，得到],[Bound the two absolute values below first by $i-a,b-j$ and then by $a-i,j-b$. This yields])
  $ 2i+h+2<=a+b<=2j-h-2. $
  #b([令 $L=max(0,floor((a+b-h)/2))$，$R=floor((a+b+h+3)/2)$。有 $i<L$ 且 $j>=R$。非空时 $R-L>=h+1$，故 $L+(n-R)<=n-1-h$。利用两数乘积不超过其和的平方的四分之一，得到],[Set $L=max(0,floor((a+b-h)/2))$ and $R=floor((a+b+h+3)/2)$. Then $i<L$ and $j>=R$. For a nonempty level, $R-L>=h+1$, so $L+(n-R)<=n-1-h$. Bounding the product by a quarter of the squared sum gives])
  $ 4N_h <= 4 L max(0,n-R) <= (n-1-h)^2 quad (0<=h<n). $
  #b([每个点对节省几步就被计入几层。将各层相加，得到],[A pair saving $d$ steps is counted on exactly $d$ levels. Summing gives])
  $ D({(a,b)})=sum_(h=0)^(n-1) N_h <= 1/4 sum_(j=0)^(n-1) j^2 = (n(n-1)(2n-1))/24. $
  #b([三条捷径分别计数即得 $A<=S_v<=M_n$。结合第 1 节的两个下界即得结论。若高赔率区间内两次最优之间存在一次严格落败，便会与 $x^2<M_n$ 矛盾。],[Adding the three single-edge bounds gives $A<=S_v<=M_n$. Apply both lower bounds from §1. A strict loss between two wins in the stated interval would contradict $x^2<M_n$.])
  #note(b([该界限制的是三次观测中的第一次。更晚的概率仍可能出现一次新的最优布局切换。],[This restricts the first observation in a return. A later change to a new winning layout remains possible.]))
  #pagebreak()
  #top("03",[一个端点只移动一格],[Moving one endpoint by one step])
  #b([称两布局相邻，若它们共享两条捷径，第三条捷径只把一个端点沿路径移动一格，且移动后布局合法。下述结论只需要两两比较。],[Two layouts are neighbors if they share two shortcuts and the third changes by shifting one endpoint one step along the path, preserving legality. A pairwise comparison suffices here.])
  #boxy[
    #b([*定理 2*　若相邻布局在 $p<q<r$ 出现回归，则],[*Theorem 2.* For a return between neighbors at $p<q<r$,])
    $ p <= 1-1/floor(n/2), quad p>=1/2 ==> r-p>=1/(n-1)^2. $
  ]
  #sub([起点上界],[Starting probability])
  #b([单独开通移动的边时，任一原有最短路至多多走一步即可改用新边。若原本没有节省，节省量就无从下降。另两条边的单边贡献抵消，由第 2 节第零层的计数，$4A<=4N_0<=(n-1)^2$。],[With only the moved edge open, a route using its old position can use the new one for at most one extra step. Zero saving cannot decrease. The two unchanged singleton contributions cancel, so the zeroth level in §2 gives $4A<=4N_0<=(n-1)^2$.])

  #b([令 $m=floor(n/2)>=2$。若 $x>m-1$，第 1 节推出 $A>=m^2+m-1>m^2$，而 $(n-1)^2/4<=m^2$。因此 $x<=m-1$，转回概率即得第一式。],[Put $m=floor(n/2)>=2$. If $x>m-1$, §1 gives $A>=m^2+m-1>m^2$, contradicting $(n-1)^2/4<=m^2$. Thus $x<=m-1$. Convert back to probability.])
  #sub([概率间隔],[Width in probability])
  #b([设 $p>=1/2$，于是 $x>=1$。由 $f(1)>=0$ 和 $B>2C$ 得 $C<A$ 及 $B<=A+C$，从而 $0<K:=A+B+C<=4A$。将得分差除以正概率 $s$，得到整数系数二次式],[For $p>=1/2$ we have $x>=1$. Since $f(1)>=0$ and $B>2C$, we get $C<A$ and $B<=A+C$. Hence $0<K:=A+B+C<=4A$. Divide the gain difference by the positive probability $s$ to obtain the integer quadratic])
  $ (G_v(s)-G_w(s))/s = A-(2A+B)s+K s^2. $
  #b([该式在 $p,r$ 处非负，在 $q$ 处为负，因此有两个不同的实根落在 $[p,r]$。判别式为正整数，根距至少 $1/K$，这就给出所需下界。],[Its values at $p,r$ are nonnegative and its value at $q$ is negative. Both distinct real roots lie in $[p,r]$. Their distance is at least $1/K$ because the discriminant is a positive integer. This proves the claim.])
  #tab((1fr,1fr,1fr,1fr,1fr,1fr),[$n$],[18],[26],[40],[100],[1000],[$k$],[36],[63],[123],[495],[15 799],[$p_"cap"$],[$8/9$],[$12/13$],[$19/20$],[$49/50$],[$499/500$])
  #note(b([$k$ 为定理 1 的最小整数证书。最后一行是定理 2 的上界，未断言可以取到。],[$k$ is the least integer certificate in Theorem 1. The last row gives the ceiling from Theorem 2. Attainment is not asserted.]))

  #pagebreak()
  #top("04",[七个顶点给出的无穷族],[An infinite family from seven vertices])
  #b([*定理 3*　相邻布局可以同时达到线性起始赔率与 $n^(-2)$ 量级的间隔。对每个整数 $L>=0$，取七点核心，在左、右各增加 $L$ 和 $R=4L+9$ 个顶点。总阶为 $n=5L+16$。所有布局均含 $(0,2),(0,6)$。第三条边在 $V,W,J$ 中依次为 $(1,5),(2,5),(1,6)$。编号均相对于核心，整体平移 $L$。],[*Theorem 3.* Linear initial odds and order $n^(-2)$ spans occur for neighbors. For integer $L>=0$ extend a seven-vertex core by $L$ vertices on the left and $R=4L+9$ on the right. Thus $n=5L+16$. Keep $(0,2),(0,6)$ and use $(1,5),(2,5),(1,6)$ respectively for the third edge of $V,W,J$. Add $L$ to each core label.])
  #image("core.svg",width:100%,alt:b("七点核心的两种布局，第三条边从一、五变为二、五","Seven-vertex core. The changing edge joins 1 to 5 in V and 2 to 5 in W."))
  #b([*证明*　按第 1 节的规则，将点对限制在核心全部、从左端开始、到右端结束、仅两端点四种情形，得到四个三元组。],[*Proof.* Compute four profiles as in §1 by restricting pairs to the whole core, pairs starting at the left end, pairs ending at the right end, and the two ends alone.])
  #tab((.45fr,1fr,1fr,1fr,1fr),[],[$P_0$],[$P_l$],[$P_r$],[$P_e$],
    [$V$],[(35,53,21)],[(21,29,11)],[(17,26,10)],[(9,13,5)],
    [$W$],[(31,52,20)],[(18,29,11)],[(16,27,10)],[(8,13,5)],
    [$J$],[(33,51,19)],[(20,29,11)],[(20,31,11)],[(10,14,5)])
  #b([可逐边用 $d'_(i j)=min(d_(i j),d_(i a)+1+d_(b j),d_(i b)+1+d_(a j))$ 算表，初值为 $abs(i-j)$。延长段上的点须经端点进入核心。同一侧的点对无节省。故总得分为 $P_0+L P_l+R P_r+L R P_e$。代入得],[Starting at $abs(i-j)$, insert each open edge $(a,b)$ by the update $d'_(i j)=min(d_(i j),d_(i a)+1+d_(b j),d_(i b)+1+d_(a j))$. Tails enter through their attachment vertices. Pairs on one tail save nothing. The full profile is $P_0+L P_l+R P_r+L R P_e$. Substitution gives])
  $ Q_V(t)-Q_W(t)=(t-c)^2-3, quad c=2L+4. $
  #b([在 $c-2,c,c+2$ 处差依次为 $1,-3,1$。起始赔率 $c-2>=n/8$，而两次胜出之间的概率间隔为],[At $c-2,c,c+2$ the gaps are $1,-3,1$. Starting odds are $c-2>=n/8$. The two winning observations span])
  $ (c+2)/(c+3)-(c-2)/(c-1) = 4/((2L+3)(2L+7)) <= 49/n^2. $
  #b([这与定理 2 的两个量级相符。但 $J$ 的三元组逐项严格大于两者。例如 $J-V$ 为 $(4L^2+20L+25,4L^2+29L+43,4L+7)$，$J-W$ 为 $(8L^2+36L+38,4L^2+25L+35,4L+8)$。所以这两个布局从未全局最优。],[Both orders in Theorem 2 are attained. Yet $J-V$ is $(4L^2+20L+25,4L^2+29L+43,4L+7)$ and $J-W$ is $(8L^2+36L+38,4L^2+25L+35,4L+8)$ componentwise. Thus neither layout ever leads globally at positive finite odds.])
  #pagebreak()
  #top("05",[单调整数收益表的精确界],[The exact bound for monotone tables])
  #b([允许任意三项的单调非负整数收益表，空集收益为零，全集收益至多为整数 $H>=0$。路径节省量是其中一类，因 $d_F(i,j)>=1$，可取 $H=sum_(i<j)(j-i-1)=binom(n,3)$。],[Allow any nonnegative integer payoff on subsets of three items, monotone under inclusion, zero on the empty set and capped by an integer $H>=0$. Path savings qualify with $H=sum_(i<j)(j-i-1)=binom(n,3)$ since distinct vertices are at distance at least one.])
  #boxy[
  #b([*定理 4*　$H<=2$ 时不存在回归。$H>=3$ 时，在所有这类表的两两比较中，起始赔率的最大值是满足下式的最大正整数 $k$。],[*Theorem 4.* There are no returns for $H<=2$. For $H>=3$ the greatest starting odds among all pairs of such tables equal the largest positive integer $k$ satisfying])
  $ (k+1)(k+2)+2<=3H. $
  ]
  #b([*上界*　把各单项与包含它的两对比较并累加，得 $S<=T<=3U$。若 $S=T$，六个比较全都取等，六个值相同，故 $3$ 整除 $S$。于是],[*Upper bound.* Sum the six comparisons of a singleton with an incident pair to get $S<=T<=3U$. Equality $S=T$ forces all six comparisons to be equalities, hence all six values coincide and $3$ divides $S$. Thus])
  $ E:=A+B+3C=3U_v-(T_v-S_v)-(3U_w-T_w)-S_w<=3H. $
  #b([取等时 $3$ 同时整除 $A,B$。对整数 $0<=k<=x$，由第 1 节],[Equality forces both $A$ and $B$ to be divisible by three. For integer $0<=k<=x$, §1 yields])
  $ E=a+b(k+1)+C(k^2+2k+3)>=(k+1)(k+2)+2. $
  #b([若 $k<x$，则 $a>=1,b>=3$，故 $E>=(k+2)(k+3)+1$。若 $3H$ 恰为此下界，则 $a=1,b=3,C=1$ 且 $E=3H$，但 $B^2-4A C=b^2-4a C=5$ 不能被 3 整除。因此 $3H>=(k+2)(k+3)+2$。取 $k=0$ 排除小容量，取最大可行整数排除更大的起点。],[If $k<x$, then $a>=1,b>=3$, giving $E>=(k+2)(k+3)+1$. If $3H$ equals this lower bound, then $a=1,b=3,C=1$ and $E=3H$, but $B^2-4A C=b^2-4a C=5$ is not divisible by three. Thus $3H>=(k+2)(k+3)+2$. Take $k=0$ for small caps, or the largest admissible integer to exclude any later start.])

  #b([*达到上界*　置 $d=ceil(k(k+1)/3)$，$s=3d-k(k+1) in {0,1}$，$t=3d+2k+1$。因 $k^2+3k+4$ 不能被 3 整除，$t<=3(H-1)$。令 $v$ 的单项和双项均为 $d$，全集为 $H$。令 $w$ 单项为 $(s,0,0)$，双项为 $floor((t+i)/3)$，$i=0,1,2$，全集为 $H-1$。三对值之和为 $t$ 且均至少为 1，故合法。差为 $(x-k)(x-k-1)$，在两根打平，中间落败。],[*Attainment.* Set $d=ceil(k(k+1)/3)$, $s=3d-k(k+1) in {0,1}$, $t=3d+2k+1$. Since $k^2+3k+4$ is never divisible by three, $t<=3(H-1)$. Give $v$ all singles and pairs equal to $d$ and full value $H$. Give $w$ singles $(s,0,0)$, pairs $floor((t+i)/3)$ for $i=0,1,2$ and full value $H-1$. These pairs sum to $t$ and each is at least one, so both tables are valid. The gap $(x-k)(x-k-1)$ ties at the roots and loses between them.])

  #pagebreak()
  #top("06",[高赔率区间的切换次数],[Counting changes at high odds])
  #boxy[
  #b([*定理 5*　取递增赔率 $x_0<dots<x_m$，$x_0>=n^(3/2)/2$。若每次观测都有唯一严格领先的三元组 $v_i$，且相邻两次不同，则 $m<=3n^(5/2)$。],[*Theorem 5.* Take increasing odds $x_0<dots<x_m$ with $x_0>=n^(3/2)/2$. Suppose each observation has a unique strictly leading profile $v_i$ and successive leaders differ. Then $m<=3n^(5/2)$.])
  ]
  #b([*证明*　记 $t=sqrt(n)>=2$，$M=t^6/4$，$D=t^4/2$。由第 2、5 节，$S<=M$，$T<=3binom(n,3)<=t^6/2$。对相邻两次的胜者 $v,w$ 和赔率 $x<y$，将 $f(x)>0>f(y)$ 各除以相应赔率后相减，有],[*Proof.* Write $t=sqrt(n)>=2$, $M=t^6/4$, $D=t^4/2$. Sections 2 and 5 give $S<=M$, $T<=3binom(n,3)<=t^6/2$. For consecutive winners $v,w$ at odds $x<y$, divide the inequalities $f(x)>0>f(y)$ by the respective odds and subtract. Then])
  $ x y (U_v-U_w)<A<=M<=x^2. $
  #b([因此整数 $U$ 不下降。若相等，则 $A>0$，交点满足 $1/y<B/A<1/x$。定义势函数],[The integer $U$ cannot decrease. When it stays constant, $A>0$ and the crossing satisfies $1/y<B/A<1/x$. Define])
  $ Phi(v,x)=(M+D)U_v-S_v-D^3/x. $
  #b([势函数不下降。若 $U$ 上升，$S$ 的变化至多抵消 $M$，故势函数至少增加 $D$。若 $U$ 不变且 $A>=D$，同样成立。],[This potential never decreases. If $U$ rises, the change of $S$ can cost at most $M$, leaving an increase of at least $D$. A flat step in $U$ with $A>=D$ also adds at least $D$.])

  #b([只剩连续两步 $x<y<z$，两步的 $U$ 均不变且 $A_1,A_2<=D$。两个交点分处 $(1/y,1/x)$、$(1/z,1/y)$，分数相减通分后分子为正整数。故],[Consider two consecutive steps $x<y<z$ with constant $U$ and $A_1,A_2<=D$. The two fractions lie in $(1/y,1/x)$ and $(1/z,1/y)$ respectively. Subtraction over a common denominator gives a positive integer numerator. Hence])
  $ 1/x-1/z > B_1/A_1-B_2/A_2 >=1/(A_1 A_2) >= 1/D^2. $
  #b([势函数的末项已增加至少 $D$。每两步一组，余下一步用单调性，得 $m D<=D+2(Phi_m-Phi_0)$。首个胜者在 $x_0$ 处不输给末个胜者，故],[The last term alone adds at least $D$. Pairing steps and using monotonicity for any leftover step gives $m D<=D+2(Phi_m-Phi_0)$. The first leader beats or ties the last at $x_0$, so])
  $ U_m-U_0<=T_0/x_0 + S_0/x_0^2 <= t^3+1. $
  #b([因此 $Phi_m-Phi_0<=(M+D)(t^3+1)+M+D^3/x_0$。代入并用 $t>=2$ 得],[Consequently $Phi_m-Phi_0<=(M+D)(t^3+1)+M+D^3/x_0$. Substitution and $t>=2$ give])
  $ m<=2t^5+2t^3+2t^2+3<=3t^5. $
  #note(b([第 5 篇的全区间上界为 $9binom(n,3)$。此处较小的增长指数仅适用于随规模收缩的高概率区间。],[Paper V bounds changes over the whole range by $9binom(n,3)$. The smaller exponent here applies only to a shrinking interval near probability one.]))
  #pagebreak()
  #top("07",[核验、比较与开放问题],[Verification and open questions])
  #b([用独立的广度优先搜索重新计算三组旧例。布局 $V$ 的三条边为 $(a,c),(a,d),(b,d)$，$W$ 把 $b$ 改成 $b+1$。下表核对两者的差系数。全局最优性证明见原稿。],[An independent breadth-first search recomputes three earlier comparisons. Layout $V$ has $(a,c),(a,d),(b,d)$ and $W$ replaces $b$ by $b+1$. The table checks gap coefficients. Global optimality is treated in the cited manuscripts.])
  #tab((.6fr,1.65fr,1.3fr,1fr),[$n$],[$(a,b,c,d)$],[$(A,B,C)$],[#b([原稿],[Paper])],
    [18],[(2,6,10,15)],[(24,16,2)],[#ref("04",[IV])],
    [26],[(3,9,15,22)],[(51,34,3)],[#ref("06",[VI])],
    [40],[(5,14,23,34)],[(135,57,6)],[#ref("07",[VII])])
  #b([例如 18 点的差为 $2(x-2)(x-6)$。两根对应概率 $2/3,6/7$，起始上限 $8/9$ 比第一根更晚。定理 2 排除的是太晚开始的回归。],[At order 18 the gap is $2(x-2)(x-6)$, with ties at probabilities $2/3,6/7$. The ceiling $8/9$ lies above the first tie, as required. Theorem 2 rules out returns that start too late.])
  #sub([形式化范围],[Formal scope])
  #b([Lean 4.19.0 核验最短路、七种非空状态的得分恒等式及五个定理的核心不等式与构造。区间结论对应 #raw("no_gap")。渐近记号和旧例对照为书面推论或独立计算。],[Lean 4.19.0 checks shortest paths, the seven-state gain identity, and the inequalities and constructions behind all five theorems. The interval claim is #raw("no_gap"). Asymptotic interpretations and earlier comparisons are deductions or separate computations.])
  #block(inset:10pt,fill:rgb("#f0f4f7"),width:100%,[
    #set text(size:10.2pt)
    #raw("1    global_return     terminal_bound    discrete_bound\n2    one_step          step_width\n3    adjacent          parabola          family    competitor\n4    boundary          last_integer      strict_cap\n5    late_changes      high_switches",block:true)
  ])
  #b([第 #ref("05",[V]) 篇提供路径模型与延长公式。第 #ref("08",[VIII]) 篇研究另一放大族。第 #ref("20",[XX]) 篇讨论 $p=1/4$ 附近的隔离性。仍待解决的问题是，是否存在无穷多个路径规模，使同一个布局能先后两次全局最优且中间严格落败？不同规模可选不同布局。],[Paper #ref("05",[V]) supplies the path model and extension formula. Paper #ref("08",[VIII]) studies another scaled family. Paper #ref("20",[XX]) treats isolation near $p=1/4$. Can infinitely many path orders exhibit a global return, with a possibly different layout at each order? The question remains open here.])
  #note(b([以上链接均指向 Zijia Zhang，2026，《路径图上的随机捷径》系列工作稿。作者发起并指导研究。ChatGPT 参与问题设计、推导、形式化、计算、作图和双语撰写。本文未经同行评审，不主张文献优先权。],[Linked papers are working manuscripts by Zijia Zhang, Stochastic Shortcuts on a Path (2026). The author initiated and directed the project. ChatGPT assisted in formulation, proofs, formalization, computation, illustration and bilingual writing. No peer review or priority claim.]))

  ]
}
