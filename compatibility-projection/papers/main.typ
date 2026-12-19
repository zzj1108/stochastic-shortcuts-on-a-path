#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([两个方向切片的共同响应],[A common response for two direction slices])
  set document(title:if zh {"两个方向切片的共同响应"} else {"A common response for two direction slices"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 117 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 117]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([假设三基线都各有七个分支。利用两个输入和一个固定分支，共点约束可归结为两个方程共享同一响应值。],[Suppose each of three bases has seven arms. Using two inputs and one fixed arm, concurrence reduces to two equations sharing the same response.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([坐标和分支的选择],[Choosing coordinates and arms])

#b([采用 #prior("116") 的局部坐标假设，三基线不共点。按 #prior("115") 在 $B$ 上选定把 $(0,1,1)$ 映到 $O$ 的分支，第二逆像为 $(0,m,1)$。两目标不同，故 $m != 1$。],[Assume the local chart of #prior("116") for three nonconcurrent bases. By #prior("115") fix the arm on $B$ sending $(0,1,1)$ to $O$. Its other inverse image is $(0,m,1)$. Distinct targets imply $m != 1$.])

#b([在 $E$ 上分别指定 $i=0,1$。设对应第二参数为 $u,v$。若它们相同，则两个分支共享一个映射，故相同，与首逆像不同矛盾。],[On $E$ prescribe $i=0,1$ and call the second parameters $u,v$. Equality would identify the two arms through a shared entry, contradicting distinct first inverse images.])

#pagebreak()
#top([2],[同一响应的两次使用],[Using one response twice])

#b([任取七元域元素 $k$，在 $H$ 上指定首逆像 $(k,1,0)$，第二逆像记作 $(1,f,0)$。该分支在两个检验中保持不变。],[For each field element $k$ prescribe $(k,1,0)$ on $H$ and write its second inverse image as $(1,f,0)$. Keep this arm fixed in both tests.])

#b([当 $i=0$ 时，测试点取 $(u+k,1,1)$。若 $u+k != 0$，共点定理要求],[For $i=0$ test $(u+k,1,1)$. When $u+k != 0$, concurrence requires])

$ 1 = m + f(u+k). $

#b([当 $i=1$ 时，测试点为 $(a,1-a,1)$，其中 $a$ 不等于零或一。此时要求],[For $i=1$ test $(a,1-a,1)$ with $a$ different from zero and one. Now])

$ a=v+k(1-a) quad arrow.r.double quad 1-a=m+f a. $

#b([这里 $f$ 可以随 $k$ 改变，但两式不能独立选取 $f$。程序枚举全部 343 组三参数，只有两组退化情形同时通过。],[The response $f$ may depend on $k$ but cannot be chosen separately for the two tests. Enumeration of all 343 parameter triples leaves just two degenerate cases.])

#sub([核验范围],[Verification scope])
#code("coord117 · slices117")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
