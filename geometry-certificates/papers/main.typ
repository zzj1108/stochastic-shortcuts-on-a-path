#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([饱和的封闭判据与失败次数间隙],[Closure characterizes saturation with a gap in failure counts])
  set document(title:if zh {"饱和的封闭判据与失败次数间隙"} else {"Closure characterizes saturation with a gap in failure counts"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 168 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 168]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([对中心 C 中每一点和每条不过它的线，检查二者张成的 57 点候选集是否对两点连线封闭。记未通过的点线对数为 E，全部紧邻集数为 d。检验只涉及 C 上的点线关联。],[For each point of C and each line missing it, test the 57-point candidate they span for closure under joins. Let E count failed pairs and d be the full tight degree. The test uses only incidence on C.])
#sub([主要结论],[Result])
#b([饱和等价于所有候选封闭。若有一次失败，则至少有 223440 次失败，占所有试验的五分之一。由第 160 篇，这也给出判别 401 星形中心的纯关联条件。],[Saturation is equivalent to closure of every candidate. One failure implies at least 223440 failures, a fifth of all trials. By Paper 160 this gives an incidence criterion for the center of a star of size 401.])
#boxy(align(center,[$ E + 2793 d = 400 times 2793 $]))
#note(b([前置结果],[Background]) + [  ] + prior("159") + [ · ] + prior("160") + [ · ] + prior("165") + [ · ] + prior("167"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([第 167 篇给出每点成功次数为删去该点的邻集数的 49 倍。每个邻集删去 57 点，故成功次数的总和为 49 乘 57 再乘 d。减去成功次数即得恒等式。取零失败给出饱和，反向同理。],[By Paper 167 the successes per point equal 49 times its deletion count. Each neighbor deletes 57 points, so successes total 49 times 57 times d. Subtraction gives the identity and zero failures characterize saturation.])
#boxy(align(center,[$ E > 0 ==> d <= 320 ==> E >= 80 times 2793 $]))
#b([若不是全部通过，由第 159 篇，度数至多为 320。代入即得间隙。没有证明零失败不可实现，也没有声称所有中间度数都能实现。],[If a trial fails, Paper 159 bounds the degree by 320. Substitution gives the gap. This neither rules out zero failures nor asserts realizability of all intermediate degrees.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([CertificatesMain.lean]). #b([关键定理],[Key declarations]) #code([tally168, geometry168, gap168]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
