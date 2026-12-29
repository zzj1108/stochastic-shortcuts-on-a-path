# 最优外点分配的偶度分解

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

固定最优内部选择后，最短表示与一种受限制的边着色一一对应。每种颜色诱导一个偶度图，且有精确的可用性判别。

## I　单个彼得森副本的三元组表示

令 R 为第806篇剩余图。在长度二十的表示中，每条剩余边恰有一个外点 q 补全，所有非剩余边都没有外部项。因为每条剩余边至少要一次，任何额外使用都会超支。以 q 为边的颜色。

对边 uv，颜色 q 合格恰当它既不邻 u、v，也不邻它们在副本中的唯一中心。若 q 接触副本点 a，则不合格的边恰为过 a 的六条和中心为 a 的三条，二者不交。

## 没有遗漏的外部条件

点对 qv 在边界中为零，当且仅当 v 的 q 色度为偶。外点之间没有任何贡献。因此每个颜色类都是偶度图，反过来这种着色逐边产生合法表示。

非空颜色类至少含一个圈。R 至多十五边，故颜色至多五种。是否可达取决于五个星的三角形能否同时闭合。

## 核验范围

Lean 从残余计数推出无重复，并检查颜色数上限。逐边的双射在正文。

对已知七度模型中的彼得森副本，逐一计算四十个外点可补的内部非边，比较直接与中心判据。

## 外点允许的边数

对已知七度模型中的彼得森副本，逐一计算四十个外点可补的内部非边，比较直接与中心判据。

       touched    apices     eligible    excluded
             0         4           21           9
             1         4           21           9
             2         4           21           9
             3         4           21           9
             4         4           21           9
            25         4           21           9
            26         4           21           9
            27         4           21           9
            28         4           21           9
            29         4           21           9

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P807.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S807
    theorem uniqueUse (a b l : Nat) (h : a+b=l) (u : l <= a) :
        b=0  /\  l=a := by omega
    theorem cap (r c : Nat) (h : 3*c <= r) (u : r <= 15) :
        c <= 5  /\  (c=5  ->  r=15) := by omega
    theorem exclude : 30-6-3=21  /\  10*(7-3)=40 := by decide
    #print axioms uniqueUse
    #print axioms cap
    #print axioms exclude
    end S807

