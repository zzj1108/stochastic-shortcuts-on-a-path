#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([分支亏损与两个高重数点],[Arm deficits and two points of high multiplicity])
  set document(title:if zh {"分支亏损与两个高重数点"} else {"Arm deficits and two points of high multiplicity"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXXIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
    #v(-3pt)#line(length:100%,stroke:.6pt+linecol)],
    footer:context [#line(length:100%,stroke:.55pt+linecol)
    #v(-4pt)#sans(b([研究工作稿  ·  2026 年 12 月 19 日],[WORKING MANUSCRIPT   /   19 DEC 2026]),sz:9pt,color:deep)#h(1fr)#sans(counter(page).display("1 / 1",both:true),sz:10pt)])
  set text(font:("Libertinus Serif","Noto Serif CJK SC"),size:b(12.6pt,13.1pt),lang:b("zh","en"),fill:deep)
  set par(leading:b(0.80em,0.63em),justify:true,spacing:0.86em)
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
  #sans(b([组合数学  /  网络优化   ·   第 133 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 133]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([设 57 个紧邻集共同删去一点，形成第 101 篇的平面。每条基线选取一族不同分支，记其大小为 a。第 132 篇保留的满线族记为 W。这里计数的是带基线标记的分支，允许不同基线的分支重合。],[Work in the common-deletion plane of 57 tight neighbors from Paper 101. Select distinct arms on each line and write a for their local count. Let W be the regular full lines retained in Paper 132. Arms are counted with their base labels, even if different bases yield the same set.])
#sub([主要结论],[Result])
#b([若分支总数至少 351，则存在阈值 k 为五或六，使得至多九条线满足 a 加 k 不超过八。W 非空，且其中每条线至少有两个不同点各自属于至少 k 条 W 中的线。],[For a total of at least 351 arms, one threshold k equal to five or six leaves at most nine lines with a plus k at most eight. The family W is nonempty and every member has two distinct points each on at least k members of W.])
#boxy(align(center,[$ 351 <= sum_B a_B <= 285 + 2 F $]))
#note(b([前置结果],[Background]) + [  ] + prior("124") + [ · ] + prior("132"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([第 124 篇说明六分支也能补全。因此非满线至多给五个分支，满线至多给七个，满线数 F 至少为 33。当 F 至多为 38 时取五。每条至多三个分支的线至少损失两个名额，总损失至多十。否则取六。每条至多两个分支的线相对七个名额至少损失五个，总损失至多 48。],[Six arms force completion by Paper 124. A nonfull line contributes at most five and a full one at most seven. Thus F is at least 33. For F at most 38 take five. Each line with at most three arms loses at least two slots from the displayed bound, with at most ten lost in total. Otherwise take six. A line with at most two arms loses at least five from seven, with at most 48 lost overall.])
#boxy(align(center,[$ |W| - 1 > 7 + 7(k-2) $]))
#b([第 132 篇给出 W 至少有 F 减二条线。固定其中一条，其余各线恰与它相交一次。若仅一个点能达到阈值，则这个点至多容纳七条其他线，余下七点各至多容纳 k 减二条，与上式矛盾。],[Paper 132 retains at least F minus two lines. Fix one. Every other retained line meets it once. If only one point could reach the threshold, it could take at most seven other lines and the other seven points at most k minus two each. This contradicts the strict inequality above.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([LossMain.lean]). #b([关键定理],[Key declarations]) #code([pivots133, loss133]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
