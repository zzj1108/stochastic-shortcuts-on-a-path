#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([四步紧交换重复使用同一点],[A repeated vertex in four tight exchanges])
  set document(title:if zh {"四步紧交换重复使用同一点"} else {"A repeated vertex in four tight exchanges"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([LXXXV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 85 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 85]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.6pt,14.4pt))
#set par(leading:b(1.04em,0.86em))
  #sub([摘要],[Abstract])
#b([设五个 400 点独立集在假设的 57 度摩尔图中依次作紧交换且不立即折返。首、中、末三项必有一个共同点，同时避开第二和第四项。这个点唯一。],[Consider five independent 400-sets in a hypothetical degree-57 Moore graph joined by tight exchanges without immediate reversal. Exactly one point occurs in the first, middle and last sets while avoiding the second and fourth.])

#sub([两个候选点],[Two candidate vertices])
#b([依次记五项为 $A,B,C,D,E$。每步新增 57 点，隔一项的两个集合必须不同。由 #prior("74")，$A inter (C without B)$ 和 $C inter (E without D)$ 各有一点。目标是证明两点相同。],[Write the sets as $A,B,C,D,E$. Each step adds 57 points and sets two steps apart are distinct. By #prior("74"), both $A inter (C without B)$ and $C inter (E without D)$ are singletons. We show their points coincide.])

$ L=(A without B) inter (E without D), quad H=(B without A) inter (D without E). $
#boxy[#b([若 $L$ 中没有点属于 $C$，则其中任意两点各在 $H$ 中有至少六个邻点。实际上 $L$ 至少有两点，$H$ 至多有八点。],[If $L$ avoids $C$, any two of its points each see at least six vertices in $H$. Yet $L$ has at least two points and $H$ has at most eight.])]
#b([因为 $L$ 中的点本来就避开 $B,D$，假设它们也避开 $C$，即可在 $B,C,D$ 上应用 #prior("83") 的两步估计。两个不同顶点最多共享一个邻点，要求 $H$ 至少有 11 点，矛盾。],[Points of $L$ already avoid $B,D$. Avoiding $C$ permits the two-step estimate of #prior("83") over $B,C,D$. Two distinct vertices have at most one common neighbor, requiring at least eleven points in $H$, a contradiction.])

#pagebreak()
#top([1],[核算两侧容量],[Computing both capacities])
#b([由 #prior("79")，相隔二、三、四步时单侧差集大小分别为 105、147、180。把距离代入 #prior("78")，得到下表中的交集大小。],[By #prior("79"), one-sided differences at two, three and four steps are 105, 147 and 180. Substitution in #prior("78") yields the intersection counts below.])

#tab((1fr,1fr,1fr),[∩],[$D$],[$E$],[$A without B$],[1],[3],[$B without A$],[43],[36])
#b([第一行增加二，故至少有两点属于 $L$。第二行减少七，所以 $H$ 的大小是七加上 $(B without A) inter (E without D)$ 的大小。],[The first row increases by two, giving at least two points in $L$. The second drops by seven. Thus the size of $H$ is seven plus the size of $(B without A) inter (E without D)$.])

#b([从 $B$ 看 $D,E$，距离从 105 变为 147。由转移表，$B$ 中仅有一点属于 $E without D$，加项至多为一。至此两侧界都已证明。],[Viewed from $B$, the step from $D$ to $E$ goes from 105 to 147. The transition table gives just one point of $B$ in $E without D$. This bounds the extra term by one and completes both estimates.])

#sub([适用范围],[Scope])
#b([7 度对照图中，程序从第一个基点遍历 41,160 条四步不立即折返游走。只有 2520 条出现同一点重复，故不能用低度模型替代上述计数。],[In the degree-seven model the script enumerates 41,160 four-step walks without immediate reversal from its first base. Only 2520 have a repeated point of this kind. The parameter-specific count is essential.])

#code("Trade.Four.len · Four.sizes · Four.repeatPoint")
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
