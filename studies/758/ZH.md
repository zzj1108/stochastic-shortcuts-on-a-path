# 奇表两端的零行单射

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

每条奇表边上，一端的零行邻点数严格小于另一端的奇表度。所有可用见证点可按中心分组，组内剩余个数为偶。

## I　运输奇偶与局部消去

记 Z 为第751篇矩阵 V 的零行。若 xy 是奇表边，取 x 的任一属于 Z 的原图邻点 a。因为 AH 的 a 行为零，坐标 y 接收到偶数次，其中一次来自 x。必另有 H 的 y 邻点 b 也邻接 a。

这样的 b 不邻 x，且 a 是唯一共同中心。故不同 a 对应的候选池不交。设 z 为 x 的这类邻点数，l 为 y 的奇表度。

    l = 1+z+2u+r

池内除去一个见证后还有偶数个，累计二倍 u。池外再扣除 x 后有 r 个。取等时每池单点，且所有其余伙伴都出现。

若 a 与 y 本身相邻，二者依然可以有这样的 b，因为 yb 是非边。证明没有假定 a 在活动集内。

## 核验范围

Lean 从非空分组与互异选择核验容量，给出取等刻画。

独立构造小图，遍历有序非边和全部可选中心，检查见证池两两不交。

## 不同中心的伙伴池

独立构造小图，遍历有序非边和全部可选中心，检查见证池两两不交。

     degree   pairs   pools tested    max collision
          3      60            180              0
          7    2100          14700              0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P758.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S758
    theorem witnesses (z l u r : Nat) (p : l=1+z+2*u+r) :
        z < l  /\  (l=z+1  iff  u=0  /\  r=0) := by omega
    theorem separate {\u03b1 : Type} (f : \u03b1  ->  \u03b1) (u v b : \u03b1)
        (x : f b=u) (y : f b=v) : u=v := x.symm.trans y
    #print axioms witnesses
    #print axioms separate
    end S758

