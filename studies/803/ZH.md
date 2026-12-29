# 四点星的精确代价函数

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

对星内任意六位需求，最少内部面数与剩余单边数之和等于不选面、选一个面、选两个面的最小值。给出只读交数的公式。

## I　单个彼得森副本的三元组表示

第802篇每个星是四点完全图。令 Q 是想在六条边上读出的奇性集合。每选一个三点面花一，切换三条边。剩下不符合的边各花一。后者对应含两个副本点和一个外点的三元组。

设 h 为 Q 的大小，a 为它与单面边集的最大交数，b 为它与四圈的最大交数。则局部最优费用为

    c(Q) = min(h, h+4-2a, h+6-2b)

任意两面相交于一边，对称差恰是四圈，三个四圈都能出现。四面的边界之和为零，因为每边出现两次。故三面用补面替代可省二，四面全部撤去可省四。余下三类直接按交数扣去重复。

## 选面的奇偶约束

每加一面，付费加一而剩余边数改变奇数。任意方案的总费用都与 h 同奇偶。因此一个不最优的内部选择至少多付二。

## 核验范围

Lean 检查六十四种需求和十六种选择的互补性与截断。

按边数和最小费用统计需求个数，并记录单个需求可拥有的最少及最多最优选择。

## 全部需求的价格

按边数和最小费用统计需求个数，并记录单个需求可拥有的最少及最多最优选择。

      edges     cost    demands     least     most
          0        0          1         1        1
          1        1          6         1        1
          2        2         15         1        2
          3        1          4         1        1
          3        3         16         4        5
          4        2         15         1        2
          5        3          6         4        4
          6        4          1        10       10

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P803.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S803
    def bit (m i : Nat) := m/2^i%2
    def boundary (m : Nat) := (if bit m 0=1 then 7 else 0) ^^^
        (if bit m 1=1 then 25 else 0) ^^^ (if bit m 2=1 then 42 else 0) ^^^
        (if bit m 3=1 then 52 else 0)
    def weight (m : Nat) := bit m 0+bit m 1+bit m 2+bit m 3+bit m 4+bit m 5
    def fee (q m : Nat) := weight m+weight (q ^^^ boundary m)
    theorem complements : forall  i : Fin 16,
        boundary i.val=boundary (15-i.val)  /\ 
        weight i.val+weight (15-i.val)=4 := by decide +kernel
    theorem price : forall  i : Fin 64, forall  j : Fin 16,
        fee i.val j.val%2=weight i.val%2  /\ 
        (2 < weight j.val  ->  fee i.val (15-j.val)+2 <= fee i.val j.val) := by 
        decide +kernel
    #print axioms complements
    #print axioms price
    end S803

