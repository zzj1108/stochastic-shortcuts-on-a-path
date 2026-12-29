# 六个远点对唯一根的恢复

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若轻点的六个伙伴全部来自同一个彼得森副本，且恰为其全部远点，那么这六点决定根。七名候选伙伴最多容纳七个这样的根。

## V　副本下界与零副本检验

取一个彼得森副本，根的三个邻点彼此不邻。六个远点各与其中一个相邻，因此在远点内部度为二。围长至少五迫使这六点构成一个六圈，且因副本诱导，这也是宿主在这六点上的全部边。

六圈上相邻点没有共同邻点，相隔两步的点已有圈上中心。每个根邻点须连接两个远点，这两个位置只能相对。故只要知道六点集合，即可找到三个对面点对，取它们在宿主中的唯一共同中心。三中心中任意两个的唯一共同邻点就是根。

## 不依赖六圈的编号

将第846篇的 W 补足七个符号。对每个恰属于一个副本且干净的轻点，其 H 行就是远点集。记下唯一未使用的符号。相同符号决定同一六点集，从而决定同一个根。若 W 不足六点便没有这样的根。

## 核验范围

Lean 穷举六圈上的对面配对并验证补点编码容量。程序在彼得森图的十个根逐个重建。

按每个根计算远点集内部边数、对面点对数、中心数及恢复根。

## 根的两步恢复

按每个根计算远点集内部边数、对面点对数、中心数及恢复根。

     root    edges   pairs    centers   recovered
        0        6       3          3           0
        1        6       3          3           1
        2        6       3          3           2
        3        6       3          3           3
        4        6       3          3           4
        5        6       3          3           5
        6        6       3          3           6
        7        6       3          3           7
        8        6       3          3           8
        9        6       3          3           9

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P847.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S847
    def near (x y : Fin 6) : Bool := (x.val+1)%6==y.val || (y.val+1)%6==x.val
    theorem opposite : forall  x y : Fin 6, x != y  ->  near x y=false  -> 
        (forall  z : Fin 6, near x z=true  ->  near y z=false)  -> 
        (x.val+3)%6=y.val := by decide +kernel
    theorem code : forall  i j : Fin 7,
        (forall  q : Fin 7, q != i  iff  q != j)  ->  i=j := by decide +kernel
    #print axioms opposite
    #print axioms code
    end S847

