# 孪生完全二部图的中心排斥

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若所有活动行重至少58，则孪生类及其奇表邻域同时不能为两者之间的奇表提供中心。由每个中心三角形的割容量得到新费用。

## II　副本重叠与奇修正

沿用第816篇。取 t 个孪生点为 T，公共 H 邻域为 Y，大小 k。两集不交，全部 tk 对都是 H 边，故没有一条宿主边。它们的中心必在两集之外。

记 m 为奇修正表数，P 计副本。第801篇使奇修正端点至多 m。其余活动点有至少58个伙伴需真实副本，每份给六个，故需要十次。两集合内至少预留十倍 t 加 k 减 m 的差。

## 割上的两份容量

每条未由奇修正支付的跨对属于一个副本，副本必含中心。中心的三个副本邻点在两侧的数量之积至多二，即使第三点落在两侧之外也成立。若两集外的副本关联数为 J，得到

    tk <= 2J+m        J+10(t+k) <= 10(P+m)
    78t+1160 <= 20(P+m)+m

这里最后一式只用了 k 至少58。若把三对全算进割，分母78会被错误地削弱。

## 核验范围

Lean 证明三角割容量并由中心关联记录推出孪生类上限。

把中心的一次副本关联看成三个邻点，列出两侧及剩余区域的全部计数。

## 三角形的割容量

把中心的一次副本关联看成三个邻点，列出两侧及剩余区域的全部计数。

      class    partners    rest    cross
          0           0       3        0
          0           1       2        0
          0           2       1        0
          0           3       0        0
          1           0       2        0
          1           1       1        1
          1           2       0        2
          2           0       1        0
          2           1       0        2
          3           0       0        0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P817.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S817
    theorem triangle : forall  i j : Fin 4, i.val+j.val <= 3  -> 
        i.val*j.val <= 2 := by decide +kernel
    theorem cap (t k P m J : Nat) (a : 58 <= k) (b : t*k <= 2*J+m)
        (c : J+10*(t+k) <= 10*(P+m)) : 78*t+1160 <= 20*(P+m)+m := by
      have h := Nat.mul_le_mul_left t a
      rw [Nat.mul_comm t 58] at h
      omega
    #print axioms triangle
    #print axioms cap
    end S817

