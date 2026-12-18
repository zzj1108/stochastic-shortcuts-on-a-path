#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([三条随机捷径的等分极值与超单位概率预算],[Equal allocation for three stochastic shortcuts beyond unit budget])
  set document(title:if zh {"三条随机捷径的等分极值与超单位概率预算"} else {"Equal allocation for three stochastic shortcuts beyond unit budget"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXXVI  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 36 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 36]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
  #b([在单位路径上放置三条独立开通的免费双向捷径。给定开通概率 $p=(x,y,z)$，用 $V(p)$ 表示在所有端点布局中最小的平均最短距离。固定概率总和时，何种分配使这个最优距离最大？我们把 #prior("35") 的等分结论扩展到总和超过 1 的区域，并保留原有的定量差距。],[Place three independent, zero-cost, bidirectional shortcuts on the unit interval. For opening rates $p=(x,y,z)$ let $V(p)$ be the minimum mean shortest distance over endpoint layouts. Which allocation maximizes this optimized distance at fixed total rate? We extend the equal-allocation result of #prior("35") beyond total rate one with the same quantitative gap.])
  #sub([定理 1　固定总和的最大值],[Theorem 1　Maximum at fixed total rate])
  #b([令 $p in [0,1]^3$，$s=x+y+z$，$q=s/3$，$P=((x-y)^2+(x-z)^2+(y-z)^2)/6$。],[Take $p in [0,1]^3$, $s=x+y+z$, $q=s/3$ and $P=((x-y)^2+(x-z)^2+(y-z)^2)/6$.])
  #boxy[$ 0<=s<=5/4 quad ==> quad V(p)+P/300 <= V(q,q,q). $]
  #b([因此，只有等分达到最大值。总和超过 1 时，把全部预算交给一条边已不可行。本文不判定这一区间的最小值，也不把 $5/4$ 视作临界点。],[Only equal rates attain the maximum. Above one, concentrating the whole budget on a single edge is infeasible. We leave the minimum in this range open and do not assert a threshold at $5/4$.])
  #pagebreak()
  #top([1],[六种标号与两个系数],[Six labelings and two coefficients])
  #b([端点满足 $0<=a_i<=b_i<=1$，允许重合。先选布局，再抽取开通状态。距离对单位区间内两个独立均匀点取平均。固定等分时的最优布局，记恰开一条、恰开两条的各三个状态的距离之和为 $S,T$，全开距离为 $U$。全闭距离为 $1/3$。],[Endpoints satisfy $0<=a_i<=b_i<=1$, with coincidences allowed. Choose a layout before sampling activations. Average the distance over two independent uniform points. Fix a minimizing layout at equal rates. Let $S,T$ sum the three state distances with exactly one and exactly two open edges, respectively. Write $U$ for the all-open distance. The closed distance is $1/3$.])
  #b([对该布局取六种概率标号的平均。每一项均至少为 $V(p)$。展开八个状态，令 $H=q^3-x y z$，得到],[Average the six assignments of rates to this layout. Each cost is at least $V(p)$. Expanding the eight states with $H=q^3-x y z$ gives])
  $ V(p)+A P+B H <= V(q,q,q), $
  $ A=(1-2S+T)/3, quad B=U-T+S-1/3. $
  #b([由算术几何平均和三次舒尔不等式 $s^3+9x y z>=4s(x y+x z+y z)$，代入 $P=s^2/3-x y-x z-y z$，得到],[AM–GM and Schur’s inequality $s^3+9x y z>=4s(x y+x z+y z)$, with $P=s^2/3-x y-x z-y z$, give])
  $ 0<=H<=4s P/9<=5P/9. $
  #boxy[#b([所以只需控制 $A$ 和 $A+5B/9$。后者同时依赖 $S$ 和 $T$。],[It suffices to bound $A$ and $A+5B/9$. The second endpoint couples $S$ and $T$.])]
  #pagebreak()
  #top([2],[在同一布局上联合估计],[A joint estimate on one layout])
  #b([只需处理 $1<=s<=5/4$。令 $t=q/(1-q) in [1/2,5/7]$。去掉全闭项并除以 $q(1-q)^2$，目标变为 $S+t T+t^2 U$。使用 #prior("17") 的状态下界和比较布局上界，所有小数均为精确有理数。],[It remains to treat $1<=s<=5/4$. Put $t=q/(1-q) in [1/2,5/7]$. Subtract the closed term and divide by $q(1-q)^2$ to minimize $S+t T+t^2 U$. We use the state bounds and comparison layout of #prior("17"). All decimals are exact.])
  #tab((2fr,1fr,1fr,1fr),[],[$S$],[$T$],[$U$],b([任意布局下界],[Lower bounds]),[0.58578],[0.42465],[0.07674],b([比较布局上界],[Witness caps]),[0.59914],[0.49181],[0.13181])
  #b([比较边为 $(a,c),(a,d),(b,d)$，四点依次为 $(174771,281289,681191,832689)/10^6$。最优性给出],[The witness uses $(a,c),(a,d),(b,d)$ with ordered coordinates $(174771,281289,681191,832689)/10^6$. Optimality yields])
  $ S+t T<=K(t)=0.59914+0.49181t+0.05507t^2. $
  #b([下列三个不等式的左端均为凸二次式，在两个端点直接代入即可。],[Each left side below is convex quadratic. Direct substitution at both endpoints suffices.])
  $ K(t)-0.42465t &<=0.676, \
    K(t)-0.550t &<=0.58578, \
    K(t)+(2-t)0.550 &<=1.686. $
  #b([前两式分别给出 $S<=0.676$ 和 $T<=0.550$。再把 $(2-t)T$ 加到联合界，得 $S+2T<=1.686$。],[The first two give $S<=0.676$ and $T<=0.550$. Adding $(2-t)T$ to the joint estimate now gives $S+2T<=1.686$.])
  #pagebreak()
  #top([3],[差距与可复核性],[Gap and verification])
  #b([结合上页的界，直接得到],[The bounds of the previous page imply])
  $ A >= (1-2(0.676)+0.42465)/3 > 1/300, $
  $ A+5B/9 = 4/27-(S+2T)/9+5U/9 $
  $ >=4/27-1.686/9+5(0.07674)/9>1/300. $
  #b([取两个系数的非负权 $P-9H/5$ 和 $9H/5$，即得 $A P+B H>=P/300$。较小总和的情形用 #prior("35")。由于 $P$ 为平方和的六分之一，唯一最大值条件随即成立。],[Weight the two coefficients by $P-9H/5$ and $9H/5$, both nonnegative, to get $A P+B H>=P/300$. Apply #prior("35") for lower budgets. The sum of squares defining $P$ proves uniqueness.])
  #boxy[#b([例如 $(1,1/4,0)$ 与等分 $(5/12,5/12,5/12)$ 相比，前者的最优距离至少小 $13/14400$。],[For example, the optimized distance at $(1,1/4,0)$ is at least $13/14400$ smaller than at $(5/12,5/12,5/12)$.])]
  #sub([证明索引],[Proof index])
  #b([Lean 4.19.0 的 #code[ExcessMain.lean] 中，#code[joint] 给出联合界，#code[bound] 和 #code[equality] 给出定理。#code[checks/check.py] 独立积分比较布局，并复算端点。],[In #code[ExcessMain.lean] for Lean 4.19.0, #code[joint] proves the coupled estimate. #code[bound] and #code[equality] finish the theorem. The script #code[checks/check.py] independently integrates the witness and checks both endpoints.])
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
