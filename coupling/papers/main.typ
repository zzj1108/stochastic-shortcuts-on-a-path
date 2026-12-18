#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([允许相关开通时随机捷径的最优联合分布],[Optimal joint activation laws for stochastic shortcuts])
  set document(title:if zh {"允许相关开通时随机捷径的最优联合分布"} else {"Optimal joint activation laws for stochastic shortcuts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([XXXIX  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 39 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 39]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
  #sub([摘要],[Abstract])
  #b([给定每条捷径必须达到的开通概率，允许不同捷径之间具有任意相关性。若总和不超过 1，最优安排是让各边互斥开通。我们同时刻画所有最优布局及联合分布，并给出偏离互斥时的距离损失下界。],[Each shortcut must meet a prescribed opening probability, but dependence between shortcuts is unrestricted. If the rates sum to at most one, mutually exclusive openings are optimal. We characterize every minimizing layout and joint law and quantify the loss from overlap.])
  #sub([定理 1　固定边际概率],[Theorem 1　Prescribed marginals])
  #b([在单位区间预先放置 $k$ 条免费双向捷径，可重复。令 $p_i$ 是第 $i$ 条边开通的概率，$s=sum_i p_i$，$N$ 是实际开通条数。对开通状态及两个独立均匀点取平均，最短距离期望 $J$ 满足],[Place $k$ free bidirectional shortcuts on a unit interval, allowing duplicates. Let $p_i$ be the opening probability of label $i$, $s=sum_i p_i$, and $N$ the actual count. Averaging over activations and two independent uniform points, mean shortest distance $J$ satisfies])
  #boxy[$ J>= (1-s)/3+s m + E[max(N-1,0)]/30, $ $ m=(2-sqrt(2))/3. $]
  #b([若 $s<=1$，前两项之和恰为最小值。等号条件针对这一最小值，详见第 2 节。],[If $s<=1$, the first two terms sum to the exact minimum. Section 2 characterizes equality with this minimum.])
  #pagebreak()
  #top([1],[从联合分布到距离下界],[From joint laws to distance])
  #b([对每个开通集合 $A$，记其概率为 $w_A$，状态平均距离为 $D(A)$。所有开通集合构成有限空间。也允许将同一集合拆为多个样本点，以下计算只用概率非负、总和为 1。],[Write $w_A$ for the probability of open set $A$ and $D(A)$ for the corresponding mean distance. The set of all such subsets is finite. Splitting one subset into several sample points changes nothing. We need only nonnegative masses summing to one.])
  $ p_i=sum_(A: i in A) w_A, quad sum_A w_A |A| = sum_i p_i=s. $
  #b([定义 $L(r)=1/3+r(m-1/3)$。#prior("38") 给出的逐状态不等式是],[Define $L(r)=1/3+r(m-1/3)$. The pointwise inequality from #prior("38") reads])
  $ D(A)-L(|A|)>=max(|A|-1,0)/30. $
  #b([两侧乘以 $w_A$ 再求和，即得定理的下界。其中损失项可直接由空集概率计算。],[Multiplying by $w_A$ and summing proves the lower bound. Its overlap term can be read from the probability of the empty set alone.])
  $ E[max(N-1,0)]=s-1+w_(emptyset). $
  #boxy[#b([若 $J<=L(s)+epsilon$，至少两条边同时开通的概率至多为 $30epsilon$，因为每次这种事件至少贡献一次多余开通。],[If $J<=L(s)+epsilon$, the probability of at least two openings is at most $30epsilon$. Each such event contributes at least one excess opening.])]
  #pagebreak()
  #top([2],[全部最优解],[All minimizers])
  #b([设 $s<=1$。若 $J=L(s)$，非负数 $w_A(D(A)-L(|A|))$ 的总和为零。每个正概率状态都必须单独取等。按集合大小分三类即可。],[Suppose $s<=1$. If $J=L(s)$, the nonnegative terms $w_A(D(A)-L(|A|))$ sum to zero. Every state of positive mass must therefore attain equality separately. There are three cases.])
  #tab((1fr,3fr),[$|A|$],b([取等的必要充分条件],[State equality condition]),[0],b([总是成立，裸路径平均距离为 $1/3$。],[Always, since the bare path has mean $1/3$.]),[1],b([开通边居中且长 $2-sqrt(2)$。],[The open shortcut is centered with length $2-sqrt(2)$.]),[$>=2$],b([不可能，右端至少为 $1/30$。],[Impossible, since the gap is at least $1/30$.]))
  #b([单边的唯一性由 #code[unique_anchor] 给出。每条正概率边都必须使用这一位置。边际约束随即唯一确定开通集合的分布。],[Single-edge uniqueness follows from #code[unique_anchor]. Every positive-rate edge must use this position. The marginal constraints then uniquely determine the distribution of the open set.])
  $ w_(emptyset)=1-s, quad w_(\{i\})=p_i, quad w_A=0 quad (|A|>=2). $
  #b([反过来，该分布合法，搭配上述布局即达到 $L(s)$。零概率边的位置任意。若禁止重复放置，这个构造一般不可用。],[Conversely, this law is feasible and the specified layout attains $L(s)$. Zero-rate edges are unrestricted. Banning coincident shortcuts can preclude this construction.])
  #pagebreak()
  #top([3],[同一组边际概率的两种安排],[Two laws with identical marginals])
  #b([取 $p=(1/2,1/3,1/6)$。下表列出两个联合分布，未列出的集合概率均为零。],[Take $p=(1/2,1/3,1/6)$. The table gives two joint laws. All unlisted subsets have mass zero.])
  #tab((1.4fr,1fr,1fr,1fr,1fr,1fr),b([分布],[Law]),[$emptyset$],[$\{1\}$],[$\{2\}$],[$\{3\}$],[$\{1,2\}$],b([互斥],[Exclusive]),[0],[$1/2$],[$1/3$],[$1/6$],[0],b([重叠],[Overlap]),[$1/3$],[$1/6$],[0],[$1/6$],[$1/3$])
  #b([第一行可实现 $m$。第二行无论如何布置，都至少比 $m$ 多 $1/90$。若三条边都取有理端点 $(1/5,4/5)$，独立积分脚本给出两行的实际距离分别为 $293/1500$ 与 $181/750$。这些数值仅用于检查。],[The first law attains $m$ with the optimal layout. The second costs at least $m+1/90$ for every layout. With all three chords fixed at rational endpoints $(1/5,4/5)$, independent integration gives $293/1500$ and $181/750$ respectively. These values serve as checks.])
  #sub([核验],[Verification])
  #b([Lean 4.19.0 的 #code[CouplingMain.lean] 对任意有限样本空间证明 #code[lower] 和 #code[optimal_iff]，并用 #code[exclusive] 构造保留每个边际概率的最优分布。],[In #code[CouplingMain.lean], Lean 4.19.0 verifies #code[lower] and #code[optimal_iff] for any finite sample space. The theorem #code[exclusive] constructs the optimizer and checks each marginal.])
  #note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化和双语写作。本文是未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, formalization and bilingual drafting. This working manuscript is unreviewed and makes no priority claim.]))

  ]
}
