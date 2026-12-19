#let book(zh) = {
  let b(c,e) = if zh {c} else {e}
  let deep = rgb("#132f48")
  let teal = rgb("#006f69")
  let linecol = rgb("#c7dad9")
  let headfont = ("Liberation Sans", "Noto Sans CJK SC")
  let sans(it,sz:10pt,color:teal) = text(font:headfont,size:sz,weight:"bold",fill:color,it)
  let title = b([单个方向见证下的局部投影],[Local projection from a single direction witness])
  set document(title:if zh {"单个方向见证下的局部投影"} else {"Local projection from a single direction witness"},author:"Zijia Zhang")
  set page(paper:"a4",margin:(x:21mm,top:23mm,bottom:22mm),
    header:[#sans([STOCHASTIC SHORTCUTS ON A PATH],sz:9pt)#h(1fr)#sans([CXXXIV  /  ZIJIA ZHANG],sz:9pt,color:deep)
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
  #sans(b([组合数学  /  网络优化   ·   第 134 篇],[COMBINATORICS   /   NETWORK OPTIMIZATION    ·    PAPER 134]),sz:10pt)
  #v(9pt)
  #block(width:100%,{set par(justify:false,leading:.4em);sans(title,sz:b(21pt,19.6pt),color:deep)})
  #v(3pt)
  #text(size:14pt)[Zijia Zhang] #h(1fr) #sans(b([中 文 版],[ENGLISH EDITION]))
#v(8pt)
#sub([问题与背景],[Setting])
#b([在共同删点平面中，令 B 和 H 为第 132 篇保留的满线，交于 q。取两线外一点 v。把 B 上每个点与 v 连线，取它和 H 的交点，得到投影 f。以 m 和 n 表示两线上的分支对合，选择 n 使它在 q 处与 m 的投影一致。],[In the common-deletion plane, let B and H be two regular full lines of Paper 132 meeting at q. From v outside both, project B to H by joining each point to v and intersecting H. Denote this map by f. Let m and n be arm involutions on the two lines, matched at q.])
#sub([主要结论],[Result])
#b([对 B 上一点 p，若过 p 和 v 的线 E 有一个分支把 v 送到 p，则投影在 p 处传递这对分支。无需假设 E 是满线。],[At a point p of B, the matched arms commute with projection if a single arm on the line E through p and v sends v to p. Fullness of E is unnecessary.])
#boxy(align(center,[$ n(f(p)) = f(m(p)) $]))
#note(b([前置结果],[Background]) + [  ] + prior("125") + [ · ] + prior("128") + [ · ] + prior("132"))
#pagebreak()
#top([02],[证明与核验],[Proof and verification])
#b([若 p 是 q，结论已经给定。否则在 H 上取把 f(p) 送到 f(m(p)) 的分支 U。满性保证存在，且 U 是对合。第 125 篇的移动引理应用于 B、E、H，使用 E 上指定的方向与 m、U 的反向关系，得到 m(q)、U(q)、v 共线。],[At q the claim is given. Otherwise take the arm U on H sending f(p) to f(m(p)). Fullness supplies it, and it is involutive. Apply the movement lemma of Paper 125 to B, E and H using the specified direction on E and the reversed steps of m and U. The points m(q), U(q) and v are collinear.])
#boxy(align(center,[$ U(q) = f(m(q)) = n(q) $]))
#b([同一输入的像唯一确定分支，所以 U 就是 n。另一个有用事实是，以同一中心经第三条过 q 的线投影两次，相当于直接投影。因为中间点始终在同一条射线上，返回原线也恢复原点。],[The image of one input determines the arm, hence U equals n. A second useful fact concerns two projections from the same center via a third line through q. They equal the direct projection because the intermediate image stays on one ray. Returning to the original line recovers the original point.])
#sub([形式化范围],[Formal scope])
#b([本篇的 Lean 4.19.0 证明见],[The Lean 4.19.0 proof is in]) #code([LocalMoveMain.lean]). #b([关键定理],[Key declarations]) #code([star134, compose134, back134]).
#v(7pt)
#note(b([研究工作稿，未经同行评审。Zijia Zhang 主导研究，ChatGPT 协助推导、形式化、复算及双语写作。],[Working manuscript, not peer reviewed. Zijia Zhang directed the research. ChatGPT assisted with derivations, formalization, checks and bilingual writing.]))
  ]
}
