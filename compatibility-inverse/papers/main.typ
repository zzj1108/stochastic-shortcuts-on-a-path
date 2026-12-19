#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([满分支基线上的逆像配对],[Pairing inverse images on a fully extended base])
  set document(title:if zh {"满分支基线上的逆像配对"} else {"Pairing inverse images on a fully extended base"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 115 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 115]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#set text(size:b(14.5pt,14pt))
#set par(leading:b(1.00em,0.77em))
  #sub([摘要],[Abstract])
#b([一条基线若有七个不同分支，指定一个目标点后，其余七点恰各有一个分支把它送到目标点。换目标点便得到两个七元集之间的双射。],[With seven distinct arms on one base, each other point maps to a prescribed target under exactly one arm. Changing the target pairs two sets of seven bijectively.])

#sub([假设与记号],[Setting])

#b([在假设的 57 度摩尔图中，紧交换指两个 400 点独立集恰好替换 57 点。中心 $C$ 的 57 个紧邻集组成族 $L$，都删去 $x in C$。由 #prior("101")，它们在 $P=N(x)$ 上的迹构成七阶射影平面。以成员名表示直线。],[In a hypothetical degree-57 Moore graph a tight exchange replaces 57 points between independent 400-sets. Let $L$ consist of 57 tight neighbors of $C$ omitting $x in C$. Their traces on $P=N(x)$ form a plane of order seven by #prior("101"). We use member names for lines.])

#b([基线 $B$ 的分支是经一次紧交换从 $B$ 到达、含 $x$ 且异于 $C$ 的集合 $A$。按 #prior("110")，记其错排为 $f_A$。],[An arm $A$ on base $B$ is a tight neighbor of $B$ containing $x$ and different from $C$. Write $f_A$ for its derangement from #prior("110").])

#sub([指定一次映射],[Prescribing one entry])

#b([称有七个不同分支的基线为满基线。在七个错排之外加一行恒等置换，得到 #prior("110") 的八阶拉丁方。固定输入 $y$ 与目标 $p != y$。],[Call a base full when it carries seven distinct arms. Append the identity row to the seven derangements, obtaining the Latin square of #prior("110"). Fix input $y$ and target $p != y$.])

#b([在输入 $y$ 的列中恰有一行输出 $p$，且不可能是恒等行。因此指定一次非对角映射即可确定分支。],[Exactly one row in the column for $y$ outputs $p$. It cannot be the identity. A single off-diagonal entry thus determines an arm.])

#pagebreak()
#top([2],[第二个逆像],[A second inverse image])

#b([固定另一目标 $q$，在刚选定的行中寻找它的逆像。将基线看作八点集，得到],[Fix another target $q$ and read its inverse image in the chosen row. Viewing the base as an eight-point set gives])

$ B without {p} arrow.r B without {q}, quad y mapsto f_A^(-1)(q), quad f_A(y)=p. $

#b([每行是置换，故逆像存在且唯一。若两个分支在同一输入上给出相同的第二个目标，则违反 #prior("110") 的逐点分离，除非分支相同。因此不同输入不能产生同一逆像。],[Every row is a permutation, so the inverse exists uniquely. Equal second inverse images would give the same output on a common input, contradicting pointwise separation in #prior("110") unless the arms agree. Distinct starting inputs thus give distinct images.])

#b([定义域和值域各有七点，故单射即双射。最后的有限计数是书面推论。核验涵盖指定映射的实现、第二逆像的存在和分支分离。],[Both sets have size seven, so injectivity implies bijectivity. This last count is a written corollary. The formal results cover realization, inverse existence and separation.])

#sub([核验范围],[Verification scope])
#code("realize115 · inverse115 · swap115")

#note(b([Lean 4.19 核验所列条件定理。附录程序提供独立的有限算例检查。],[Lean 4.19 checks the listed conditional results. The accompanying program checks finite examples independently.]))
#note(b([背景文献],[Background]) + [　C. Dalfó, #link("https://doi.org/10.1016/j.laa.2018.12.035")[A survey on the missing Moore graph], Linear Algebra and its Applications 569 (2019), 1–14.])
#note(b([Zijia Zhang 发起并指导研究，ChatGPT 协助推导、形式化、计算与双语写作。本文为未经同行评审的工作稿，不主张优先权。],[Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formalization, computation and bilingual writing. This unreviewed working paper makes no priority claim.]))

  ]
}
