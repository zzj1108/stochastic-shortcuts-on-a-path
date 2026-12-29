# 最小固定割的额外四十二张奇表

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若方向不对称且有58点割侧，奇表数至少1666。仅计算割边只能保证1624。

## III　整体费用与奇修正

记 s 为 B 超过1624的部分，t 为出割奇方向数，a 为第二层有见证点数，n 为第三层非零投影数。第775篇限制向内方向，第776与777篇限制向外方向。

    3248 <= 5t+18s         t <= 2a+8s
    27a <= 29n             56n <= 116s

在 s 至多40时，后面三项给 n 至多82，a 至多88，t 至多496。第一式却要求 t 至少506，矛盾。B 为偶数，故 s 至少42。

## 计数松弛的边界

取 s 为42，n 为87，a 为93，t 为500，已满足四式。这里的整数见证不包含原图的邻接与运输数据，因此只说明不能仅从这四式继续提高下限。

## 核验范围

Lean 对三层矩阵的合计约束作整数消元。

枚举整数余量，从两个方向独立计算许可的出割范围并核对偶性。

## 两个方向界的首次相遇

枚举整数余量，从两个方向独立计算许可的出割范围并核对偶性。

      surplus   min out    max out     feasible
           0       650          0        False
           4       636         48        False
           8       621         98        False
          12       607        146        False
          16       592        198        False
          20       578        248        False
          24       564        296        False
          28       549        348        False
          32       535        396        False
          36       520        446        False
          40       506        496        False
          42       499        522         True
          44       492        546         True
          48       477        596         True
          52       463        644         True
          56       448        696         True

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P778.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S778
    theorem cut (B s a t n : Nat) (e : B=1624+s) (h : B%2=0)
        (p : 3248 <= 5*t+18*s) (q : t <= 2*a+8*s)
        (r : 27*a <= 29*n) (u : 56*n <= 116*s) : 1666 <= B := by omega
    theorem limit : 3248 <= 5*500+18*42  /\  500 <= 2*93+8*42  /\ 
        27*93 <= 29*87  /\  56*87 <= 116*42 := by decide
    #print axioms cut
    #print axioms limit
    end S778

