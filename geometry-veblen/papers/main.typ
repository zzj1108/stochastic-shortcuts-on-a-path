#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([固定一点的封闭候选计数],[Counting closed candidates at a fixed point])
  set document(title:if zh {"固定一点的封闭候选计数"} else {"Counting closed candidates at a fixed point"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CLXVII  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 167 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 167]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([固定中心 C 的一点 x。以每条不过 x 的线为一次试验，构造第 165 篇的候选平面。即使两次产生同一平面，也分开计数。记删去 x 的全部紧邻集数为 k。],[Fix a point x in C. Each line missing x gives one trial producing the candidate of Paper 165. Trials giving the same plane are counted separately. Write k for the total number of tight neighbors deleting x.])
#sub([主要结论],[Result])
#b([2793 次试验中，恰有 49k 次给出封闭候选。因此这一点的全部试验通过当且仅当 k 为 57。未通过次数必为 49 的倍数。],[Exactly 49k of the 2793 trials give closed candidates. Thus all trials at this point pass exactly when k is 57. The failure count is a multiple of 49.])
#boxy(align(center,[$ N_x = 49 k, quad 2793 = 2850 - 57 $]))
#note(b([前置结果],[Background]) + [  ] + prior("102") + [ · ] + prior("165") + [ · ] + prior("166"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([由第 166 篇，成功的线恰为某个删去 x 的邻集所加入且不经过 x 的线。每个邻集有 57 个加入标签，其中八个经过 x，余下 49 个。两个不同邻集的余下部分不交，因为共同加入的唯一标签必须经过 x。],[By Paper 166 a successful line is precisely an addition missing x from a neighbor deleting x. Among 57 additions eight pass through x, leaving 49. These remainders are disjoint for distinct neighbors since their unique common addition must pass through x.])
#boxy(align(center,[$ 2793 - N_x = 49 (57 - k) $]))
#b([对不交并求大小即得公式。所有不过 x 的线来自 2850 个外部点，扣除 x 的 57 个邻点。若成功数等于该总数，有限集合的包含关系成为相等，反向也成立。],[Taking the cardinality of the disjoint union proves the formula. The trial set consists of the 2850 exterior vertices except the 57 neighbors of x. Equality of the success count with its size makes the finite inclusion an equality, and conversely.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([VeblenMain.lean]). #b([关键定理],[Key declarations]) #code([goodCount167, point167]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
