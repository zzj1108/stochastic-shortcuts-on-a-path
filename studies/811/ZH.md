# 任意副本族的奇偶误差界

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

把修正的奇权族转换成表示奇表图的分离三元组族，或者沿相反方向转换。两种最短长度相差至多二十倍副本数。

## II　副本重叠与奇修正

记 l(Q) 为边界恰等于 Q 的分离三元组族的最小大小，仅对可表示的图使用。任何两个表示作对称差就给出两边界对称差的表示。两个族中相同的三元组必须在求和时删去两次。

沿第801篇，M 由 F 个奇权三元组表示，Z 是所有彼得森副本非边集的对称差。逐副本使用第805篇，任意选择外点，无需在副本之间协调。由 H 等于 M 与 Z 的对称差，

    l(Z) <= 20P       abs(l(H)-l(M)) <= l(Z)       l(H) <= F+20P

若允许有共同中心的三元组，二十可换成十，但这样无法沿用分离运输的定义。对只有一个副本的抽象转换，取 M 为空，第805篇表明常数二十不可降。这一例子只检验转换规则。

## 核验范围

Lean 核对模二转换与最短长度的两侧比较。实际构造调用第805篇。

在副本加一个孤立外点的模型中改变内部面，检查两种最短表示的对称差。

## 小族的精确抵消

在副本加一个孤立外点的模型中改变内部面，检查两种最短表示的对称差。

       difference    ordered pairs     saved
                0               10        40
                4               30        36
                6               60        34

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P811.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S811
    theorem toggle (a b : Bool) : ((a ^^ b) ^^ b)=a := by
      cases a <;> cases b <;> decide
    theorem transfer (h m z F P : Nat) (a : h <= m+z) (b : m <= h+z)
        (c : z <= 20*P) (d : m <= F) :
        h <= F+20*P  /\  m <= h+20*P  /\  h <= m+20*P := by omega
    #print axioms toggle
    #print axioms transfer
    end S811

