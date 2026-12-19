#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([双计数把共同删点补全门槛降至 46],[Double counting lowers the completion threshold to 46])
  set document(title:if zh {"双计数把共同删点补全门槛降至 46"} else {"Double counting lowers the completion threshold to 46"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLVIII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 158 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 158]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在大小为 46 的共同删点族上，给每个标签赋权 w，取为重数 r 的二次式。没有七重标签时权重非负，总和为 22。此数可由两份八和两份三拼成，第 157 篇的整数余量检验不足以排除它。],[In a common-deletion family of size 46 give each label a quadratic weight w in its multiplicity r. Without sevenfold labels the weights are nonnegative and sum to 22. Two eights and two threes realize 22, so the test of Paper 157 alone cannot exclude it.])
#sub([主要结论],[Result])
#b([必有七重标签。任意至少有 46 个成员的共同删点族都能保留原成员补到 57。证明用到每一块的重数和，而非只看所有标签的总和。],[A sevenfold label must occur. Every common-deletion family with at least 46 members extends to 57 while retaining all its members. The proof uses the multiplicity sum on each block.])
#boxy(align(center,[$ w(r) = (r-6)(r-8), quad sum w(r) = 22 $]))
#note(b([前置结果],[Background]) + [  ] + prior("97") + [ · ] + prior("146") + [ · ] + prior("156") + [ · ] + prior("157"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([反设没有七重标签。每块上的重数和为 53，故含有奇重标签。其重数只能为一、三或五，权重至少为三。因此把各块的权重相加，至少得到 138。],[Assume no label has multiplicity seven. Each block has multiplicity sum 53, hence contains an odd multiplicity. It is one, three or five and has weight at least three. Summing weights over blocks thus gives at least 138.])
#boxy(align(center,[$ 138 <= sum_B sum_(y in B) w(r_y) = sum_y r_y w(r_y) <= 5 times 22 = 110 $]))
#b([反过来，正权标签至多出现五次，双计数给出上界 110，产生矛盾。由第 146 篇加入一个新成员，再用第 157 篇。该推导没有断言 46 是最小门槛。],[Conversely every positive weight occurs at most five times. Double counting gives the incompatible upper bound 110. Add a member by Paper 146 and invoke Paper 157. This does not establish that 46 is optimal.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([OddLinesMain.lean]). #b([关键定理],[Key declarations]) #code([force158, extend158]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
