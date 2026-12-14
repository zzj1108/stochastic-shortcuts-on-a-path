#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let navy = rgb("#142e47")
  let teal = rgb("#006f68")
  let rust = rgb("#a23f1a")
  let muted = rgb("#425970")
  let sans = "Noto Sans CJK SC"
  let title = b([路径图上三条随机捷径的切换上界与回归障碍],[Switch bounds and obstructions to re-entry for three stochastic shortcuts on a path])
  set document(title:title,author:"Zijia Zhang")
  set page(paper:"a4",margin:(left:20mm,right:20mm,top:21mm,bottom:21mm),
    header: context [
      #set text(font:sans,size:9pt,fill:teal,weight:"bold")
      #b([路径图上的随机捷径  /  第五篇],[STOCHASTIC SHORTCUTS ON A PATH  /  V])
      #h(1fr) #text(fill:muted)[ZIJIA ZHANG   /   2026.12.14]
      #v(-3pt)
      #line(length:100%,stroke:0.55pt+rgb("#b3c7ce"))
    ],
    footer: context [#set text(font:sans,size:8.6pt,fill:muted)
      #b([研究工作稿   ·   主要定理经 Lean 核验   ·   未经同行评审],[WORKING MANUSCRIPT   ·   MAIN THEOREMS CHECKED IN LEAN   ·   NOT PEER REVIEWED])
      #h(1fr) #counter(page).display("1 / 1",both:true)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(13.5pt,13.5pt),lang:b("zh","en"),fill:navy)
  set par(leading:b(12.3pt,10.6pt),justify:true,spacing:0.72em)
  show math.equation.where(block:true): set block(above:0.57em,below:0.57em)
  let sec(t)=block(above:15pt,below:10pt,text(font:sans,weight:"bold",size:13.2pt,fill:teal,t))
  let top(t)=block(above:0pt,below:13pt,text(font:sans,weight:"bold",size:19.5pt,fill:navy,hyphenate:false,t))
  let tag(t)=text(font:sans,weight:"bold",fill:teal,t)
  let boxnote(t)=block(width:100%,inset:(x:11pt,y:8pt),fill:rgb("#eef7f6"),stroke:(left:2.3pt+teal),t)
  let small(t)=block(text(size:b(11.1pt,11.3pt),fill:muted,t))
  let tab(cols,..args)=block(width:100%,
    text(size:b(11.2pt,11.7pt),table(columns:cols,align:center+horizon,inset:6pt,stroke:none,
    fill:(x,y)=>if y==0 {rgb("#d9eae9")} else if calc.odd(y) {rgb("#f2f6f8")} else {white},..args)))
  [
    #top(title)
    #text(font:sans,size:11.5pt,weight:"bold")[Zijia Zhang] #h(1fr)
    #text(font:sans,fill:muted,size:9.2pt)[#b([组合优化 · 概率图模型 · 形式化证明],[Combinatorial optimization · Random networks · Formal proof])]
    #v(5pt)

    #b([在路径上预设三条单位捷径，各自以相同概率独立开通。随着开通概率提高，最小化期望总距离的布局能切换多少次？一个曾经失去最优性的布局又能回来几次？本文给出仅依赖顶点数的上界，并证明两种特别容易混淆的回归现象在任意大规模下都能分离。],[Choose three unit shortcuts on a path. Each is independently available with the same probability. As this probability rises, how often can the optimizer of expected total distance change? How often can a particular layout regain optimality? We give bounds in terms of the number of vertices and separate two notions of re-entry at every order above 18.])

    #boxnote[
      #tag(b([主要结果],[Main results.])) #b([令 $H=binom(n,3)$。严格领先的收益组合至多切换 $9H$ 次，固定布局的全局回归次数小于 $3H$。若仅保留整数收益和随开通集合增长的单调性，这两个上界在数量级上都不能改进。对路径图，我们还证明最优布局中每条捷径的跨度都有线性下界。],[Put $H=binom(n,3)$. There are at most $9H$ switches between strict leaders and fewer than $3H$ global returns of a fixed layout. Both orders in $H$ are sharp if we retain only integral payoffs and monotonicity under inclusion. On a path we also prove a linear lower bound on the span of every optimal shortcut.])]
    #sec(b([一个顶点改变了什么？],[What changes with one more vertex?]))

    #b([前作 \[1\] 在 $P_(18)$ 上证明了全局最优顺序中的 $A,B,A$。在右端添一个顶点后，A 和 B 仍会相互反超两次，但第三种布局 E 在整个开区间都严格优于二者。],[Paper IV \[1\] proved a global $A,B,A$ pattern on $P_(18)$. Append one vertex on the right. A and B still reverse order twice, but a third layout E strictly beats both throughout the open probability interval.])
    #align(center,image("extension.svg",width:98%))
    #small(b([图 1　横轴为开通概率。每行只比较左侧列出的布局。第 3 行只表示 E 击败 A 和 B，不声称 E 在全部布局中最优。第 5 节给出任意双端延长的证明。],[Figure 1. Horizontal scale in availability probability. Each row compares only the listed layouts. The last row certifies that E beats A and B. Global optimality of E is not asserted. Section 5 treats extensions at both ends.]))

    #b([本文未解决两个问题，即真实路径上会发生回归的规模是否有无穷多个，以及同一布局能否全局回归两次。],[Two questions remain open here. Do infinitely many path orders permit global re-entry? Can one layout return globally twice?])
  ]
  pagebreak()
  [
    #top(b([1　计数对象与路径上界],[1   What is counted and what is bounded]))

    #b([在 $n>=4$ 个顶点的无向路径 $P_n$ 上，从 $0$ 开始编号。一个布局预先选取三条不同的无向非路径边，允许共享端点。所有边长度为 1。路径边总可通行，捷径分别以概率 $0<p<1$ 独立开通。],[Label the vertices of the undirected path $P_n$ from zero, with $n>=4$. Fix three distinct nonedges before observing availability. They may share endpoints. All edges have length one. The path is always present. Each shortcut is available independently with probability $0<p<1$.])

    #b([对开通集合 $J$，令 $g(J)$ 为相对于原路径节省的无序点对距离总和。把恰开通一、二、三条时各状态的收益分别求和，得到组合 $v=(S,T,U)$。空集收益为零。最大化期望收益等价于最小化期望总距离。],[For an available subset $J$, let $g(J)$ be the reduction in the sum of distances over unordered pairs. Sum these savings over states of sizes one, two and three to obtain the profile $v=(S,T,U)$. The empty state saves zero. Minimizing expected total distance is equivalent to maximizing])
    $ G_v (p)=p Q_v (p), quad Q_v (p)=S(1-p)^2+T p(1-p)+U p^2. $

    #b([不同布局可能共享同一组合。下文只区分不同组合。若递增的 $j+1$ 个概率处各有严格领先者，且相邻领先者不同，称为 $j$ 次切换的见证。孤立的并列不单计一次。],[Different layouts may share a profile. We distinguish profiles only. A witness of $j$ switches is a list of $j+1$ increasing probabilities with strict leaders, consecutive leaders being different. An isolated tie is not counted as a switch.])

    #b([固定一个组合，取 $0<x_0<y_0<x_1<dots.h<y_(m-1)<x_m<1$。若它在各 $x_i$ 全局最优（可并列），在各 $y_i$ 严格落败，就见证了 $m$ 次回归。],[For a fixed profile take $0<x_0<y_0<x_1<dots.h<y_(m-1)<x_m<1$. If it is globally optimal at each $x_i$, allowing ties, and strictly beaten at every $y_i$, this witnesses $m$ returns.])
    #boxnote[
      #tag(b([定理 A],[Theorem A.])) #b([令 $a_v=S-T+U$，则任意见证均满足],[Set $a_v=S-T+U$. Every witness satisfies])
      $ j<=9H, quad m<3H, quad m<=(a_v+2H)(x_m-x_0). $]
    #sec(b([整数约束从何而来],[Why the coefficients are bounded]))

    #b([任意不同顶点之间距离至少为 1，故各状态收益至多为],[Distinct vertices remain at distance at least one. Every state therefore saves at most])
    $ H=sum_(0<=i<j<n)(j-i-1)=binom(n,3). $

    #b([最后一步按三元组的中间顶点计数。开通更多边不会增加距离，因而 $0<=S<=T<=3U$ 且 $U<=H$。例如，三个单边状态分别包含于三个不同的双边状态。第 2 节只用这些整数约束。],[The last equality counts triples by the vertex between the two ends. More edges cannot increase distances. Matching each singleton to a distinct containing pair gives $0<=S<=T<=3U$, with $U<=H$. Section 2 needs only these integer constraints.])
  
    #boxnote[#b([例如，若按概率递增依次观察到 $A,B,A$ 严格领先，便有两次切换，A 回归一次。若这三个点上只知道 A 和 B 的相对高低，则还不能据此计入全局回归。],[For example, observing strict leaders $A,B,A$ in that order witnesses two switches and one return of A. Knowing only which of A and B wins at the three points does not suffice to count a global return.])]
  ]
  pagebreak()
  [
    #top(b([2　整数判别式如何限制切换],[2   How integrality limits switching]))

    #b([把归一化收益写成 $Q_v (p)=a_v p^2+b_v p+S$，其中 $b_v=T-2S$。令 $f=Q_w-Q_v=a p^2+b p+c$。利用恒等式],[Write $Q_v (p)=a_v p^2+b_v p+S$ with $b_v=T-2S$. For $f=Q_w-Q_v=a p^2+b p+c$ use the identity])
    $ Delta=b^2-4a c=f'(p)^2-4a f(p). $
    #sec(b([一次严格切换],[One strict switch]))

    #b([设 $x<y$ 且 $f(x)<0<f(y)$。由于割线斜率是两端导数的平均，$f'(x)+f'(y)>0$。若 $a>0$，在 $x$ 处代入恒等式可知 $Delta>0$，故整数 $Delta>=1$。在 $y$ 处又有 $f'(y)^2>=Delta$，而 $f'(y)>0$，于是 $f'(y)>=1$。],[Suppose $x<y$ and $f(x)<0<f(y)$. The secant slope is the mean of the endpoint derivatives, so $f'(x)+f'(y)>0$. If $a>0$, the identity at $x$ gives $Delta>0$. Integrality yields $Delta>=1$. At $y$ we have $f'(y)^2>=Delta$ and $f'(y)>0$, hence $f'(y)>=1$.])

    #b([若 $a<0$，交换两端在论证中的作用，得到 $f'(x)>=1$。若 $a=0$，斜率本身是正整数。因此至少一端的导数差达到 1。],[If $a<0$, interchange the roles of the endpoints to obtain $f'(x)>=1$. If $a=0$, the slope itself is a positive integer. The derivative gap reaches one at some endpoint.])

    #b([定义 $Phi_v (p)=Q'_v (p)+4H p$。由 $-2H<=a_v<=H$，每个 $Phi_v$ 单调不减。又有],[Define $Phi_v (p)=Q'_v (p)+4H p$. Each $Phi_v$ is nondecreasing since $-2H<=a_v<=H$. Furthermore])
    $ Phi_v (0)=T-2S>=-3H, quad Phi_v (1)=2U-T+4H<=6H. $

    #b([因此 $Phi_w (y)>=Phi_v (x)+1$。沿着切换见证相加即得 $j<=9H$。这里不要求两个采样点之间只有一次切换，也不需要先求出交点。],[Thus $Phi_w (y)>=Phi_v (x)+1$. Summing along a switch witness gives $j<=9H$ without locating crossings. The sampled leaders need not be consecutive along the envelope.])
    #sec(b([一次回归需要多宽的区间？],[How much probability space does a return need?]))

    #b([若 $x<y<z$ 且 $f(x),f(z)<=0<f(y)$，两段割线斜率异号，故 $a<0$ 且 $f'(x)>0>f'(z)$。由内点 \$ 处的恒等式 $Delta>=1$，在两端应用它得 $f'(x)>=1$ 和 $f'(z)<=-1$。于是],[If $x<y<z$ and $f(x),f(z)<=0<f(y)$, the opposite secant signs imply $a<0$ and $f'(x)>0>f'(z)$. The identity at $y$ gives $Delta>=1$. At the endpoints it gives $f'(x)>=1$ and $f'(z)<=-1$. Therefore])
    $ 1<=-a(z-x)=(a_v-a_w)(z-x)<=(a_v+2H)(z-x). $

    #b([每次落败可选择不同的对手 $w$。对相邻见证区间求和就得到定理 A 的回归界，因为 $x_m-x_0<1$ 且 $a_v+2H<=3H$。],[A different rival may be chosen for each loss. Sum over consecutive witness intervals and use $x_m-x_0<1$ and $a_v+2H<=3H$ to finish Theorem A.])
  
    #boxnote[#b([一个直接推论是，若 $a_v+2H=0$，该组合不可能回归。否则一次回归所需的概率区间长度至少为 $1/(a_v+2H)$，因而也至少为 $1/(3H)$。],[In particular, if $a_v+2H=0$, this profile cannot return. Otherwise each return needs a probability interval of length at least $1/(a_v+2H)$ and therefore at least $1/(3H)$.])]
  ]
  pagebreak()
  [
    #top(b([3　仅凭单调整数收益能走多远],[3   The limit of monotone integer payoffs]))

    #b([本节把图距离替换为状态收益表。开通一、二、三条时的单个状态收益分别为整数 $i<=j<=k$，均非负且不超过 $H$。相应组合为 $(3i,3j,k)$。这一放宽模型保留整数性和单调性。],[In this section replace distances by state payoffs. Each state of size one, two or three pays $i,j,k$ respectively, where $0<=i<=j<=k<=H$ are integers. The profile is $(3i,3j,k)$. This relaxation preserves integrality and monotonicity.])
    #boxnote[
      #tag(b([定理 B],[Theorem B.])) #b([对每个整数 $N>=2$，取 $H=72N^2$。存在 $m+1>=N^2/4$ 个这样的组合，见证同一组合的 $m$ 次严格回归和总计 $2m$ 次切换。],[For every integer $N>=2$, put $H=72N^2$. There are $m+1>=N^2/4$ such profiles witnessing $m$ strict returns of one profile and $2m$ switches in total.])]
    #sec(b([第一步　选出概率点],[Step 1. Choose the sample probabilities]))

    #b([取 $1<=a,b<=N$ 且互素的有序对 $u=(a,b)$，按 $r_u=a/(a+b)$ 递增排序。这些分数互异。非互素点的数目至多为],[Take all coprime pairs $u=(a,b)$ in $1<=a,b<=N$ and sort by $r_u=a/(a+b)$. These fractions are distinct. The number of noncoprime pairs is at most])
    $ sum_(d=2)^N floor(N/d)^2<=N^2 (1/4+sum_(d=3)^N 1/(d(d-1)))<=3N^2/4. $
    #sec(b([第二步　在每个间隔放入一个对手],[Step 2. Insert one rival per gap]))

    #b([记 $K=3N$，基准组合为 $V=(6K^2,9K^2,8K^2)$。对每对相邻点 $u,v$，取 $(a,b)=2u+v$、$(c,d)=u+2v$，设置一个对手],[Let $K=3N$ and take the anchor $V=(6K^2,9K^2,8K^2)$. For consecutive pairs $u,v$, put $(a,b)=2u+v$ and $(c,d)=u+2v$. Introduce the rival])
    $ W=(3(2K^2-a c), 3(3K^2+a d+b c), 8K^2-3b d). $

    #b([四个坐标都不超过 $K$，故 $i<=2K^2<=j<=5K^2<=k<=8K^2$。写 $ell_((a,b))(p)=b p-a(1-p)$，展开得],[All four coordinates are at most $K$, hence $i<=2K^2<=j<=5K^2<=k<=8K^2$. Write $ell_((a,b))(p)=b p-a(1-p)$. Expansion gives])
    $ G_V (p)-G_W (p)=3p ell_(2u+v)(p) ell_(u+2v)(p). $

    #b([在闭区间 $[r_u,r_v]$ 外及两端，两个因子同号。在 $r_(u+v)$，$ell_u=-ell_v>0$，故乘积为负。每个对手只在自己的间隔内有机会超过基准，在选定的内部点严格获胜。基准在每个原分数点严格获胜，得到交替序列。此构造没有断言这些收益表能由路径实现。],[Outside the gap and at its endpoints the two factors have the same sign. At $r_(u+v)$, $ell_u=-ell_v>0$, so their product is negative. Each rival strictly wins at its chosen interior point, while the anchor wins at every original fraction. The construction makes no claim of path realizability.])
  
    #boxnote[#b([例如 $N=2$ 时，三个起始分数为 $1/3,1/2,2/3$。在其间分别插入 $2/5,3/5$，五个点的严格领先者依次为 $V,W_1,V,W_2,V$。一般地，$m>=H/288-1$，故抽象模型中的回归次数能随 $H$ 线性增长。],[For $N=2$ the original fractions are $1/3,1/2,2/3$. Insert $2/5,3/5$ in the gaps. The five strict leaders are $V,W_1,V,W_2,V$. In general $m>=H/288-1$, so the number of returns can grow linearly in $H$ in this abstract model.])]
  ]
  pagebreak()
  [
    #top(b([4　延长路径的精确公式],[4   Extending a fixed core]))

    #b([在一段核心路径 $0,…,k$ 上固定任意开通集合 $J$，将路径向左、右分别延长 $L,R$ 个顶点。捷径端点随核心整体平移。记核心中的距离为 $d$，并记 $s(i,j)=j-i-d(i,j)$，其中 $i<=j$。],[Fix any available subset $J$ on a core path $0,…,k$. Attach $L$ vertices on the left and $R$ on the right, translating the core and its shortcuts together. Write $d$ for the distance in the core and $s(i,j)=j-i-d(i,j)$ for $i<=j$.])
    #boxnote[
      #tag(b([延长引理],[Extension lemma.])) #b([记延长后的状态收益为 $g_(L,R)$，则],[Let $g_(L,R)$ be the saving in this state after extension. Then])
      $ g_(L,R)=g_(0,0)+L sum_(j=0)^k s(0,j)+R sum_(i=0)^k s(i,k)+L R s(0,k). $]

    #b([同侧新增顶点之间没有收益。左端新增顶点去往核心必经 0，故到顶点 $j$ 的收益恰为 $s(0,j)$。右端同理。跨两端的每对顶点恰好节省 $s(0,k)$。这四类贡献互不重叠。],[Pairs on the same new tail save nothing. A path from a new left vertex into the core must pass through 0, saving exactly $s(0,j)$ on the way to $j$. The right tail is symmetric. Each pair with one endpoint in each tail saves $s(0,k)$. These contributions are disjoint.])
    #sec(b([从十八点核心出发],[The 18-vertex core]))

    #b([沿用前作 \[1\] 的 A、B，另取 D、E。三个坐标分别在单条、两条和全部开通的状态上求和。下表写出延长后的收益组合 $v_0+L v_L+R v_R+L R v_(L R)$ 的全部系数。],[Use A and B from Paper IV \[1\] and two additional layouts D and E. Sum the extension formula separately over states of sizes one, two and three. The resulting profile is $v_0+L v_L+R v_R+L R v_(L R)$, with coefficients below.])
    #tab((0.5fr,2.2fr,1.45fr,1.45fr,1.2fr),
      [ID],[$v_0$],[$v_L$],[$v_R$],[$v_(L R)$],
      [A],[896, 1287, 505],[167, 226, 87],[164, 227, 87],[27, 32, 12],
      [B],[872, 1303, 503],[161, 229, 87],[161, 229, 87],[26, 32, 12],
      [D],[889, 1266, 498],[194, 258, 99],[160, 224, 86],[30, 35, 13],
      [E],[893, 1265, 498],[164, 223, 86],[190, 259, 99],[30, 35, 13])

    #b([以上四行的核心端点依次为],[The four core edge sets, in order, are])
    $ A &: (2,10),(2,15),(6,15) quad & B &: (2,10),(2,15),(7,15) \
      D &: (1,10),(1,15),(5,15) quad & E &: (2,11),(2,16),(6,16). $

    #b([先以 $d(i,j)=abs(i-j)$ 初始化。每加入 $(a,b)$，下式分别考虑不用新边、正向使用和反向使用。最短路可取简单路径，故三项穷尽可能。],[Initialize $d(i,j)=abs(i-j)$. For each added edge $(a,b)$, a simple shortest path either avoids it or takes it in one of two directions. The update is therefore exact.])
    $ d'_(i j)=min{d_(i j),d_(i a)+1+d_(b j),d_(i b)+1+d_(a j)}. $
  ]
  pagebreak()
  [
    #top(b([5　两次反超与全局回归的分离],[5   Two reversals without global re-entry]))
    #boxnote[
      #tag(b([定理 C],[Theorem C.])) #b([对所有 $L,R>=0$，第 4 节的 A、B 都有两次严格的相对次序反转。若 $L+R>0$，则存在一个固定的合法布局，在每个 $0<p<1$ 处都严格胜过二者。],[For every $L,R>=0$, A and B from Section 4 reverse their relative order twice. If $L+R>0$, a single feasible layout strictly beats both at every $0<p<1$.])]

    #b([证明。改用赔率 $x=p/(1-p)>0$，按 $F_v (x)=S+T x+U x^2$ 比较，因 $G_v=x F_v/(1+x)^3$。由上表],[Proof. Put $x=p/(1-p)>0$. Compare $F_v (x)=S+T x+U x^2$, since $G_v=x F_v/(1+x)^3$. The table gives])
    $ F_A-F_B=c-b x+2x^2, quad b=16+3L+2R, quad c=24+6L+3R+L R. $

    #b([在 $x=1,b/4,b$ 处符号依次为正、负、正。中间的符号来自],[The signs at $x=1,b/4,b$ are positive, negative and positive. The middle sign follows from])
    $ b^2-8c=64+48L+40R+9L^2+4L R+4R^2>0. $

    #b([当 $L<=R$ 时选 E，否则选 D。分别减去 A 和 B 的组合。用 $R>=L$ 且 $R>=1$ 时 $L R>=L$，以及 $L>R$ 时 $L R>=R$，逐项代入表格，两组差都满足],[Choose E if $L<=R$, otherwise D. Subtract A and B in turn. Substitution using $L R>=L$ for $R>=L$ and $R>=1$, or $L R>=R$ for $L>R$, yields the following bounds for both differences.])
    $ Delta S>=19, quad Delta T>=-11, quad Delta U>=5. $

    #b([因此归一化收益优势至少为 $19(1-p)^2-11p(1-p)+5p^2=35(p-7/10)^2+37/20>0$。在每个 $n>18$ 取 $L=0,R=n-18$ 即得一例。],[The normalized advantage is at least $19(1-p)^2-11p(1-p)+5p^2=35(p-7/10)^2+37/20>0$. Taking $L=0,R=n-18$ supplies an example at every $n>18$.])
    #sec(b([另一种尝试　按比例移动端点],[What if the endpoints move?]))

    #b([取 $n=8k+2$，共同边为 $(k,5k),(k,7k+1)$，第三边分别为 $(3k,7k+1),(3k+1,7k+1)$。在 $k=3$ 时，差为 $51-34x+3x^2$，在 $3/2,3,12$ 处符号为正、负、正。这里只验证两两反超。],[Set $n=8k+2$. Keep $(k,5k),(k,7k+1)$ and compare $(3k,7k+1)$ to $(3k+1,7k+1)$ as the third edge. For $k=3$ the difference $51-34x+3x^2$ has signs $+,-,+$ at $3/2,3,12$. This check is pairwise only.])

    #b([在 $k=4$ 时，差为 $88-59x+4x^2$，在 $[2,13]$ 上严格为负。第一种布局减去 $(3,20),(3,29),(12,29)$ 的差为 $114+54x-5x^2$，在 $x>=13$ 时严格为负。故第一种布局在 $p>=2/3$ 的整个开通概率范围内都不能最优。],[For $k=4$ the difference $88-59x+4x^2$ is negative on $[2,13]$. Subtracting the score of $(3,20),(3,29),(12,29)$ from the first layout gives $114+54x-5x^2<0$ for $x>=13$. Thus the first layout cannot win at any $2/3<=p<1$.])
  
    #boxnote[#b([这给出了两种不同的障碍。固定核心后延长，单个对手就能在整个区间胜出。按比例移动端点时，在 34 点例子中只需两个对手分段比较，就能排除目标布局在高概率区间的回归。],[Two obstructions appear here. A single rival suffices throughout the interval for the extended core. With moving endpoints at order 34, two rivals covering different intervals exclude a return of the first layout in the high-probability range.])]
  ]
  pagebreak()
  [
    #top(b([6　每条最优捷径都必须足够长],[6   Every optimal shortcut must be long]))
    #boxnote[
      #tag(b([定理 D],[Theorem D.])) #b([任取全局最优布局的一条捷径 $e=(a,b)$，$a<b$。令 $r=floor(n/30)$。则],[For any edge $e=(a,b)$, $a<b$, of a globally optimal layout, put $r=floor(n/30)$. Then])
      $ binom(n,2)(b-a-1)>= r^3. $
  
    #b([特别地，若 $n>=30$，则 $b-a-1>n/108000$。这一常数未经优化。],[In particular $b-a-1>n/108000$ for $n>=30$. The constant is not optimized.])]

    #b([证明。若 $r=0$ 显然。固定另外两条捷径的任一开通状态。把使用 $e$ 的最短路中这条边换回原路径，距离至多增加 $b-a-1$，所以 $e$ 带来的额外总收益至多为左侧。],[Proof. Assume $r>0$. Fix any availability state of the other two edges. Replacing $e$ in a simple shortest path by the original subpath costs at most $b-a-1$. The left side therefore bounds the marginal saving from $e$.])
    #align(center,image("tent.svg",width:93%))
    #small(b([图 2　上方五段中至少一段内部没有另两条捷径的四个端点。下方展开该段，灰线表示高度函数，绿色为两组顶点，弧线为替代边。],[Figure 2. At least one of five blocks has no other shortcut endpoint in its interior. Below, the tent function certifies distances between the two green sets. The arc is the replacement edge.]))

    #b([考虑 $s=0,6r,…,24r$ 对应的五个互不相交开区间 $(s,s+6r)$，选出内部无其他端点的一段。用相对坐标 $z=i-s$，令高度为 $max(0,min(z,6r-z))$。相邻顶点高度差至多 1，另两条捷径的端点高度为零。因此任意走法的长度至少为其两端高度差。],[Take the disjoint open intervals $(s,s+6r)$ for $s=0,6r,…,24r$. Choose one free of the four endpoints. In local coordinates $z=i-s$, assign height $max(0,min(z,6r-z))$. Path edges change height by at most one. Other shortcuts join vertices of height zero. Every walk has length at least its endpoint height difference.])

    #b([对 $I={0,…,r-1}$ 和 $J={2r,…,3r-1}$ 之间的 $r^2$ 对顶点，原距离仍为坐标差。加入局部边 $(r-1,2r)$ 使每对至少节省 $r$。这条边对另两条捷径的所有开通状态同时有效。若原边的上界小于 $r^3$，替代边必与原边不同。以同一开通事件耦合两条边，关闭时收益相同，开通时收益严格增大。因为 $p>0$，期望收益严格提高，矛盾。],[For the $r^2$ pairs between $I={0,…,r-1}$ and $J={2r,…,3r-1}$, distances still equal coordinate differences. The edge $(r-1,2r)$ saves at least $r$ per pair, simultaneously in every state of the other two shortcuts. If the old upper bound were below $r^3$, the replacement would necessarily be distinct. Couple the two edges using the same availability event. Savings are unchanged when the edge is absent and strictly higher when present. As $p>0$, this improves the expectation.])

    #b([最后，$n<60r$ 给出 $binom(n,2)<=1800r^2$，代回即得线性界。],[Finally, $n<60r$ gives $binom(n,2)<=1800r^2$, yielding the linear bound.])
  ]
  pagebreak()
  [
    #top(b([7　验证与研究边界],[7   Verification and scope]))

    #b([本文承接前作 \[1\]。给定若干捷径以降低平均最短路距离是已有的优化问题 \[2\]。若有 $M$ 个候选组合，经典的二阶 Davenport–Schinzel 理论给出至多 $2M-1$ 个上包络片段 \[3\]。本文的定理 A 改用整数收益上限，适用于候选很多的情形。两种界可取较小者。],[This work continues Paper IV \[1\]. Choosing shortcuts to reduce average shortest-path distance is an established optimization problem \[2\]. For $M$ profiles the classical order-two Davenport–Schinzel bound gives at most $2M-1$ envelope pieces \[3\]. Theorem A uses a bound on integer payoffs, which can help when there are many candidates. Both bounds apply.])
    #sec(b([形式化证明索引],[Formal proof index]))
    #tab((0.92fr,1.55fr),
      [#b([内容],[Result])],[#b([Lean 声明],[Lean declarations])],
      [#b([最短路与状态],[Distances and states])],[#raw("Path.shortest, Path.states")],
      [#b([定理 A],[Theorem A])],[#raw("path_bounds, return_budget")],
      [#b([定理 B],[Theorem B])],[#raw("Fractions.many, scale")],
      [#b([定理 C],[Theorem C])],[#raw("Tail.extension, Tail.separation")],
      [#b([26 点与 34 点],[Orders 26 and 34])],[#raw("Pair26.twice, Obstruction.shield")],
      [#b([定理 D],[Theorem D])],[#raw("Block.all_spans, Block.linear_span")])

    #b([入口为 #raw("ReturnMain.lean")。15 个本地模块经 Lean 4.19.0 编译通过，37 项公理报告只包含标准公理。证明直接采用独立开通模型下各状态的概率权重。附带的 Python 程序以广度优先搜索核对例子，又用有理数检查有限个抽象构造。],[Start at #raw("ReturnMain.lean"). Lean 4.19.0 checked 15 local modules. The 37 dependency reports list only standard axioms. State weights are supplied directly by the independence model. A separate Python script uses breadth-first search on the graph examples and exact rational tests on finite samples of the abstract construction.])

    #b([路径上界是否能降到低于三次的增长速度，仍待研究。定理 C 只排除固定端点的这类延长，定理 D 要求任何更大规模的构造保持足够长的捷径。],[Whether the path bounds can be made subcubic remains unsettled here. Theorem C rules out this particular extension of the fixed core. Theorem D requires every candidate in a growing family of optimizers to retain long shortcuts.])
    #sec(b([参考文献与说明],[References and disclosure]))
    #small[
      \[1\] Z. Zhang. #link("https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/d45a9ff39c50a06d62e44919c86780c0141d0d7d/phase")[#tag[Paper IV]]. #emph[Phase transitions and re-entry of optimal layouts for three stochastic shortcuts on a path]. Working manuscript, 2026.

      \[2\] A. Meyerson and B. Tagiku. #link("https://research.google/pubs/minimizing-average-shortest-path-distances-via-shortcut-edge-addition/")[#emph[Minimizing Average Shortest Path Distances via Shortcut Edge Addition]]. APPROX/RANDOM, 272–285, 2009.

      \[3\] É. Bonnet, S. Cabello and W. Mulzer. #link("https://pmc.ncbi.nlm.nih.gov/articles/PMC10550895/")[#emph[Maximum Matchings in Geometric Intersection Graphs]]. Discrete & Computational Geometry 70, 550–579, 2023, p. 573.

    #b([作者选定研究方向。ChatGPT 协助推导、证明编写、计算、制图与双语写作。本文未经同行评审，不主张优先权。],[The author selected the research direction. ChatGPT assisted with derivations, proof development, computation, figures and bilingual drafting. This manuscript has not been peer reviewed and makes no priority claim.])]
  ]

}
