# 极小覆盖在偶度约束下的价格

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

任意小于距离的极小覆盖都满足乘积界。距离与覆盖大小之差为奇数时，偶度条件迫使额外的半覆盖费用。

## I　矩形消去与小覆盖

设 J 如第701篇，W 为按包含关系极小的覆盖，大小 w 小于 g。极小性等价于每名成员至少有一个外部邻点。因此第702篇适用，并不需要四倍边数小于距离平方。

令 b 为 g 减 w，c 为交叉边数，e 为内部边数。每个交叉度至少 b。若 b 为奇数且 J 为偶度图，则每个覆盖点的总度至少 b 加一。轻侧总度恰为 c，故

    2t = (c+2e)+c >= w(b+1)+wb

当 w 偶且恰取等，所有交叉度都等于 b，内部图是一组完美匹配。此时第706篇要求核字在 W 全为一，恢复公式却使内部图为空。因此非空偶数 w 的等号仍被排除。

距离58且 w 为29时，界为856。它控制任何从较大覆盖删冗余点得到的极小覆盖。

## 核验范围

Lean 核验奇交叉基准给出的逐点与总量不等式。

列出距离58时两种奇偶门槛，最后一列再使用总边数为偶。

## 允许的覆盖规模

列出距离58时两种奇偶门槛，最后一列再使用总边数为偶。

      w   gap   product    degree floor    even total
     15    43       645             653           654
     16    42       672             672           672
     17    41       697             706           706
     18    40       720             720           720
     19    39       741             751           752
     20    38       760             760           760
     21    37       777             788           788
     22    36       792             792           792
     23    35       805             817           818
     24    34       816             816           816
     25    33       825             838           838
     26    32       832             832           832
     27    31       837             851           852
     28    30       840             840           840
     29    29       841             856           856
     30    28       840             840           840
     31    27       837             853           854
     32    26       832             832           832
     33    25       825             842           842
     34    24       816             816           816
     35    23       805             823           824
     36    22       792             792           792
     37    21       777             796           796
     38    20       760             760           760
     39    19       741             761           762
     40    18       720             720           720
     41    17       697             718           718
     42    16       672             672           672
     43    15       645             667           668

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P707.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S707
    theorem point (b k : Nat) (h : b <= k) (o : b%2=1)
        (e : k%2=0) : b+1 <= k := by omega
    theorem budget (w b t c e : Nat)
        (h : w*b <= c) (q : w*(b+1) <= c+2*e)
        (edges : t=c+e) : w*b+(w+1)/2 <= t := by
      rw [Nat.mul_add,Nat.mul_one] at q
      omega
    theorem collision (w b t c e : Nat)
        (p : w*b <= c) (q : w*(b+1) <= c+2*e)
        (edges : t=c+e) (nonempty : 0 < w)
        (recover : c=w*b  ->  e=0) : 2*(w*b)+w < 2*t := by
      rw [Nat.mul_add,Nat.mul_one] at q
      omega
    #print axioms point
    #print axioms budget
    #print axioms collision
    end S707

