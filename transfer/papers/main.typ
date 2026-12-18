#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三条随机捷径之间的严格概率转移不等式],[Strict probability transfers between stochastic shortcuts])
  set document(title:if zh {"三条随机捷径之间的严格概率转移不等式"} else {"Strict probability transfers between stochastic shortcuts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXXVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 37 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 37]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
  #b([固定两条捷径的概率总和，把一部分开通机会从较小的一条移向较大的一条。即使最优布局在转移中发生跳变，我们仍能估计优化后的距离下降量。证明允许交换标号，因此也覆盖两个初始概率相等的情形。],[Fix the sum of two opening probabilities and move some availability from the smaller to the larger. We bound the decrease of the optimized distance even if the minimizing layout jumps during the transfer. Allowing a swap of labels also covers the case of equal initial probabilities.])
  #sub([定理 1　严格转移],[Theorem 1　Strict transfer])
  #b([在单位路径上，三条免费双向捷径独立开通。令 $V$ 为两独立均匀点间期望最短距离对预先选定布局的最小值。端点可重合。若],[On a unit path three free bidirectional shortcuts open independently. Let $V$ minimize expected distance between two independent uniform points over layouts chosen in advance. Endpoints may coincide. Suppose])
  $ 0< d <= y <= x, quad x+y<=1, quad 0<=z<=1/10. $
  #boxy[$ V(x,y,z)-V(x+d,y-d,z)>=d(x-y+d)/1000. $]
  #b([特别地，在 $z$ 和 $x+y$ 固定时，最优距离随 $|x-y|$ 严格下降。取 $z=0$ 就覆盖两条捷径的全部单位预算区间。],[In particular, at fixed $z$ and $x+y$, the optimized distance strictly decreases with $|x-y|$. Setting $z=0$ covers the full unit-budget range for two shortcuts.])
  #pagebreak()
  #top([1],[保留第三条边的比较布局],[Keeping the third edge fixed])
  #b([取原概率下的一个最优布局。固定前两条边的开闭状态，对第三条边取平均。前两条都闭、仅第一条开、仅第二条开、两条都开的平均距离依次记为 $a,b,c,f$。总成本是],[Fix any optimizer at the original rates. Average over the third edge while setting the first two states to closed, first only, second only or both open. Denote these four costs by $a,b,c,f$, respectively. The cost is])
  $ M(x,y)=(1-x)(1-y)a+x(1-y)b+y(1-x)c+x y f. $
  #b([记 $m=0.196$，$w=x+y-2x y$，$h=min(b,c)$。只替换前两条边，把它们都放在单边最优位置。只要其中之一开通，距离至多为 $m$，因为增加免费边不会增大距离。两条都闭时仍是 $a$。原布局最优，故],[Write $m=0.196$, $w=x+y-2x y$ and $h=min(b,c)$. Replace the first two edges by copies of the optimal single shortcut. Whenever either opens, the cost is at most $m$, since additional free edges cannot increase distance. With both closed the cost is still $a$. Optimality implies])
  $ w h+x y f <= w m+x y m. $
  #b([由 #prior("17") 的一条、两条和三条开通时的状态下界，得到],[The one-, two- and three-edge bounds of #prior("17") imply])
  $ a >= (1-z)/3+0.19526z, $
  $ f>=f_0=0.14155(1-z)+0.07674z. $
  #pagebreak()
  #top([2],[两种转移方向],[Two orientations])
  #b([因 $4x y <= (x+y)^2<=x+y$，故 $0<2x y<=w$。又 $f_0<=m$，所以 $2h<=3m-f_0$。代入 $z<=0.1$ 得],[Since $4x y <= (x+y)^2<=x+y$, we have $0<2x y<=w$. As $f_0<=m$, this gives $2h<=3m-f_0$. Substituting $z<=0.1$ yields])
  $ a+f-2h>=a+2f_0-3m>=0.589-0.588=0.001. $
  #b([令 $R=x-y+d$，则 $0<R<=1$。若 $b<=c$，直接在原布局上转移，展开距离差为],[Put $R=x-y+d$, so $0<R<=1$. If $b<=c$, transfer on the original layout. Expanding the difference gives])
  $ M(x,y)-M(x+d,y-d) $
  $ =d R(a+f-2b)+d(1-R)(c-b). $
  #b([若 $c<=b$，转移后交换前两条边的标号。此时],[If $c<=b$, swap the labels of the first two edges after transfer. Then])
  $ M(x,y)-M(y-d,x+d) $
  $ =d R(a+f-2c)+(x-y+d(1-R))(b-c). $
  #boxy[#b([两式的末项均非负。重新优化只会进一步降低新成本，且置换标号不改变最优值，所以两种方向都给出定理 1。],[In either case the last term is nonnegative. Reoptimization can only reduce the new cost, and relabeling preserves the optimum. Both orientations therefore prove Theorem 1.])]
  #pagebreak()
  #top([3],[如何使用这个界],[Using the bound])
  #b([在固定总和的线段上，转移使两概率的差从 $r=x-y$ 变成 $r'=r+2d$。因此距离的保证下降量可以改写成 $((r')^2-r^2)/4000$。把许多小步连在一起，保证值恰好相加。],[On a fixed-sum segment, a transfer changes the rate difference from $r=x-y$ to $r'=r+2d$. Thus the guaranteed decrease equals $((r')^2-r^2)/4000$. The bounds telescope over any sequence of such steps.])
  #tab((1fr,1fr,1fr),b([原分配],[Initial pair]),b([新分配],[Final pair]),b([保证下降量],[Lower bound]),[$(0.4,0.4)$],[$(0.6,0.2)$],[$1/25000$],[$(0.6,0.2)$],[$(0.8,0)$],[$3/25000$],[$(0.4,0.4)$],[$(0.8,0)$],[$4/25000$])
  #b([表中第三条边的概率保持在同一个 $z in [0,0.1]$。证明只比较单次转移的两端，无需假设最优布局连续。对更大的第三条概率，本估计没有给出一般结论。],[The table uses the same $z in [0,0.1]$ throughout. Only the two ends of each transfer matter. We need no continuous choice of minimizer. The estimate leaves larger background rates open.])
  #sub([核验],[Verification])
  #b([Lean 4.19.0 文件 #code[TransferMain.lean] 中的 #code[curvature]、#code[gain] 和 #code[transfer] 分别证明系数界、两个方向的估计及最优值定理。],[In the Lean 4.19.0 file #code[TransferMain.lean], #code[curvature], #code[gain] and #code[transfer] certify the coefficient bound, both orientations and the optimized inequality.])
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
