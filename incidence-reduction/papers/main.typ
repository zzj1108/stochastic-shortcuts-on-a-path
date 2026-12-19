#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([无坐标的四十九线界与 441 分量界],[A coordinate-free 49-line bound and the 441 component bound])
  set document(title:if zh {"无坐标的四十九线界与 441 分量界"} else {"A coordinate-free 49-line bound and the 441 component bound"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXX  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 19 日],[WORKING MANUSCRIPT   /   19 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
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
  #sans(b([组合数学  /  网络优化   ·   第 130 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 130]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([在假设的 57 度摩尔图中，400 点独立集的紧交换图每个连通分量至多含 441 个成员。证明排除了五十条满基线同时出现的可能，完全移除了第 120 篇用于 441 上界的坐标条件。],[In a hypothetical degree-57 Moore graph every component of the tight exchange graph of independent 400-sets has at most 441 members. Excluding fifty full bases removes the chart hypothesis previously needed for the 441 bound in Paper 120.])

#sub([从连通分量到有限平面],[From components to a finite plane])

#b([设有限简单图每点度数为 57，相邻点无公共邻点，不同非邻点有唯一公共邻点。若两个 400 点独立集各有 57 点不属于对方，就称为紧邻集。把这些独立集作顶点，紧邻关系作边。],[In a finite simple 57-regular graph, adjacent vertices have no common neighbor and distinct nonadjacent vertices have one. Join two independent 400-sets if each contains exactly 57 points outside the other.])

#b([依 #prior("100")，非空连通分量有半径至多二的中心 $C$。若分量超过 441 个成员，中心有 57 个紧邻集并存在第二层。由 #prior("95")，一条不回退两步路径所恢复的点 $x$ 被全部紧邻集删去。],[By #prior("100") each nonempty component has a center $C$ of radius at most two. Above 441 members the center has 57 neighbors and there is a second layer. By #prior("95") all neighbors omit the point $x$ restored by a nonreturning two-step walk.])

#b([由 #prior("101")，第一层在 $N(x)$ 上诱导七阶射影平面。下文只用关联关系。我们将证明其中至多有 49 条满基线。],[By #prior("101") the first layer induces a plane of order seven on $N(x)$. We use only incidence to prove that at most 49 bases are full.])

#pagebreak()
#top([2],[选取六个投影中心],[Choosing six projection centers])

#b([经第一层的 $B$ 再走一步到含 $x$ 且不同于 $C$ 的集合，称所得集合为 $B$ 的分支。若有七个不同分支，就称 $B$ 满。按 #prior("124")，满基线数为 $F$ 时，分量大小至多为],[An arm of a first neighbor $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. A base with seven distinct arms is full. By #prior("124") the component size is bounded by])

$ 1+57+7F+5(57-F)=343+2F. $

#b([反设 $F >= 50$。由 #prior("127")，每条满基线的七个分支是八点完全图的一组完全匹配，每条边恰好出现一次。固定一条满基线 $B$、一个匹配 $m$ 及其中一对 $q,r$。],[Suppose $F >= 50$. By #prior("127") the arms on each full base form a factorization of the complete graph on eight points into perfect matchings. Fix a full base $B$, a matching $m$ and one pair $q,r$ in it.])

#b([未满线至多七条。若一点经过至少四条未满线，称它为坏点。三个不同坏点至少需要 $4+3+2=9$ 条未满线，因为两点只共享一条线。因此坏点至多两个。],[There are at most seven nonfull lines. Call a point bad if at least four nonfull lines pass through it. Three distinct bad points require at least $4+3+2=9$ nonfull lines because two points share just one line. Thus at most two points are bad.])

#b([交换端点的名字后，可取另一满基线 $H$ 经过 $q$。否则两个端点各需七条不同的未满线。过 $r$ 取异于 $B$ 的线 $E$，避开除 $r$ 外所有坏点。七个候选中至多两个被排除。],[After relabeling the pair, a second full base $H$ passes through $q$, since otherwise the two endpoints require fourteen nonfull lines. Choose $E$ through $r$ other than $B$ avoiding all bad points except possibly $r$. At most two of seven choices are excluded.])

#b([记 $j=E inter H$。所需六点为 $Y=E without {r,j}$。],[Writing $j=E inter H$, take $Y=E without {r,j}$.])

#boxy([#b([投影中心的选择],[Choice of centers]) #h(1fr) $abs(Y)=8-2=6$])

#align(center)[#block(width:390pt,height:134pt,{

  let seg(x,y,u,v,c)=place(alignment.top+left,line(start:(x*1pt,y*1pt),end:(u*1pt,v*1pt),stroke:1.2pt+c))

  let point(x,y,label)={

    place(alignment.top+left,dx:x*1pt-3pt,dy:y*1pt-3pt,circle(radius:3pt,fill:deep))

    place(alignment.top+left,dx:x*1pt-4pt,dy:y*1pt+4pt,label)

  }

  seg(31,15,362,15,deep)

  seg(31,15,362,115,deep)

  seg(250,1,250,123,teal)

  seg(314,15,141,48.23,teal)

  point(31,15,[$q$])

  point(250,15,[])

  place(alignment.top+left,dx:258pt,dy:17pt,[$r$])

  point(250,81.16,[$j$])

  point(250,27.29,[])

  point(314,15,[$y$])

  point(141,48.23,[$f_v(y)$])

  place(alignment.top+left,dx:232pt,dy:22pt,[$v$])

  place(alignment.top+left,dx:368pt,dy:6pt,[$B$])

  place(alignment.top+left,dx:368pt,dy:106pt,[$H$])

  place(alignment.top+left,dx:258pt,dy:106pt,[$E$])

})]

#note(b([图示仅表示关联。绿色投影线连接源点与目标点，经过所选中心。],[Incidence sketch only. The green projection line joins a source point to its image through the chosen center.]))

#pagebreak()
#top([3],[从投影得到翻转],[From projections to a reversal])

#b([对 $v in Y$，从 $v$ 投影将 $B$ 映到 $H$，固定 $q$ 并把 $r$ 送到 $j$。由 #prior("128")，每个投影都保留匹配结构。选定 $w in Y$，再从 $w$ 投影回 $B$，记复合置换为 $g_v$。],[Project from $v in Y$ to map $B$ onto $H$, fixing $q$ and sending $r$ to $j$. Each projection respects the matchings by #prior("128"). Fix $w in Y$ and project back from $w$. Denote the resulting permutation of $B$ by $g_v$.])

#b([各置换固定 $q,r$，所以保持唯一包含这条边的匹配 $m$。令 $X=B without {q,r}$。对每个 $y in X$，六个像恰好遍历 $X$。否则两个中心会同时在 $E$ 和连接 $y$ 与其投影像的另一条线上。],[Every permutation fixes $q,r$ and hence preserves the unique matching $m$ containing that pair. Put $X=B without {q,r}$. For any $y in X$ its six images exhaust $X$. Otherwise two centers lie on both $E$ and the distinct line joining $y$ to its image on $H$.])

#b([参考置换 $g_w$ 为恒等置换，故没有其他置换在 $X$ 中有固定点。若某置换交换 $a,b$，则包含这条边的匹配也被保留。由于 $q$ 固定，它在该匹配中的搭档也固定，只能是 $r$。故这条边属于 $m$。],[The reference map is the identity, so no other map fixes a point of $X$. If a map interchanges $a,b$, it preserves the matching containing that edge. The partner of the fixed point $q$ in this matching must also be fixed, hence equals $r$. Thus the edge belongs to $m$.])

#b([由 #prior("129")，某个 $g_v$ 的三次方固定 $q,r$，在其余六点上等于 $m$。对 $m$ 的每一对都能这样做。],[By #prior("129") some cube fixes $q,r$ and acts as $m$ on all six remaining points. We can do this for every pair of $m$.])

#boxy([#b([六点引理的三个核验条件],[Three checks for the six-point lemma])])

#tab(2,[#b([条件],[Condition])],[#b([理由],[Reason])],[#b([逐点遍历],[Sharp transitivity])],[$abs(X)=abs(Y)=6$],[#b([保持配对],[Matching preserved])],[$g_v m = m g_v$],[#b([二循环],[Two-cycle])],[$g_v(a)=b, g_v(b)=a arrow.r.double m(a)=b quad (a != b)$])

#pagebreak()
#top([4],[四种翻转不能共存],[Why the four reversals cannot coexist])

#b([取属于 $m$ 不同对的两点 $u,v$。记它们在 $m$ 中的搭档为 $u',v'$。取含边 $u v$ 的匹配 $n$，令 $w=n(u')$。于是 $w$ 不等于 $u,u',v$。],[Choose $u,v$ in different pairs of $m$ and denote their partners by $u',v'$. Let $n$ be the matching containing the edge $u v$ and put $w=n(u')$. Then $w$ differs from $u,u',v$.])

#b([在包含 $u,v,w$ 的至多三对之外，再选一对，记作 $Z$。固定 $Z$、翻转其他三对的置换记为 $f$。它把 $n$ 送到包含边 $u' v'$ 的唯一匹配。],[Choose a pair $Z$ outside the at most three pairs containing $u,v,w$. Let $f$ fix $Z$ pointwise and reverse the other three pairs. It sends $n$ to the unique matching containing $u' v'$.])

#b([若 $w != v'$，还可固定 $w$ 所在对而翻转其余三对，得到置换 $g$。它也把 $n$ 送到同一匹配，且 $f(u')=g(u')=u$。于是 $f(w)$ 和 $g(w)$ 都是该匹配中 $u$ 的搭档。],[If $w != v'$, take the reversal $g$ fixing the pair of $w$. It sends $n$ to the same matching, with $f(u')=g(u')=u$. Thus $f(w)$ and $g(w)$ must both be the partner of $u$ in that matching.])

#b([但 $g(w)=w$ 而 $f(w)=m(w) != w$。故 $w=v'$，即 $n$ 本身含有 $u' v'$，从而 $f$ 保持 $n$。],[Yet $g(w)=w$ and $f(w)=m(w) != w$. Hence $w=v'$. This means $n$ already contains $u' v'$, so $f$ preserves $n$.])

#b([这迫使 $Z$ 的两个固定点在 $n$ 中彼此配对，与 $m,n$ 不共享边矛盾。因此 $F <= 49$。],[The two fixed points in $Z$ must now be paired in $n$. This contradicts edge disjointness of $m,n$. Consequently $F <= 49$.])

#boxy([#b([固定一对，交换另外三对],[Fix one pair and swap the other three])])

#tab(5,[#b([固定点],[Fixed])],[$1,2$],[$3,4$],[$5,6$],[$7,8$],[$1,2$],[$-$],[$3 arrow.l.r 4$],[$5 arrow.l.r 6$],[$7 arrow.l.r 8$],[$3,4$],[$1 arrow.l.r 2$],[$-$],[$5 arrow.l.r 6$],[$7 arrow.l.r 8$],[$5,6$],[$1 arrow.l.r 2$],[$3 arrow.l.r 4$],[$-$],[$7 arrow.l.r 8$],[$7,8$],[$1 arrow.l.r 2$],[$3 arrow.l.r 4$],[$5 arrow.l.r 6$],[$-$])

#pagebreak()
#top([5],[回到连通分量],[Returning to the component])

#b([将四十九线界代回第二层计数，有],[Substitute the line bound into the two-layer estimate to obtain])

$ abs(M) <= 343+2 dot 49 = 441. $

#b([这排除了起初假设的更大连通分量。证明不需要把平面识别为标准坐标平面，也不需要分类定理。第 120 篇中更强的 408 仍带有坐标条件。这里没有证明等号可达。],[This rules out the larger component assumed at the start. Neither identification with the standard coordinate plane nor a classification theorem is needed. The stronger 408 estimate of Paper 120 still has its coordinate hypothesis. Attainment of 441 is not asserted.])

#sub([独立复算],[Independent enumeration])

#b([程序将八点完全图的 28 条边编码为比特。每步取尚未覆盖的第一条边，枚举包含它且不碰已覆盖边的完全匹配，因而每种无序分解只出现一次。],[The program encodes the 28 edges of the complete graph on eight points as bits. At each step it chooses the first uncovered edge and tries disjoint perfect matchings containing it, generating each unordered factorization once.])

#b([逐个检查 6240 个带标号分解及其中 43680 个指定匹配。36960 种情形没有允许的翻转，6720 种只有一个。此枚举独立于 Lean 证明。],[Across 6,240 labeled factorizations and 43,680 distinguished matchings, 36,960 cases allow no such reversal and 6,720 allow just one. This enumeration is independent of the Lean proof.])

#sub([核验范围],[Verification scope])
#code("clean130 · bundle130 · swapAll130 · cap130 · component130")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
