# 四级度数费用与修正端点

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在全偶分支，把异常度的四个尾部合并为每点一项费用。高度修正端点还可额外收取六个单位。

## V　副本关联与零副本障碍

在一点记 t 为经过该点的彼得森副本数，r 为异常度，c 为非零修正度。每个副本在该点有六个非邻伙伴。未修正的异常表至少需要两个副本。于是 r 至多三倍 t 加 c。若 r 正而 c 为零，第679篇的交集论证又给 t 至少四。

定义 w 为 r 达到13、16、19、22中多少个门槛。若 w 正，则 r 至少为十加三倍 w。定义 z 为 c 正且 w 正的指示量。

    12[r>0]+3w+6z <= 3t+12[c>0]+(c-4)_+

## 两种端点

无修正且 w 正时，三倍 t 不小于十加三倍 w。取三的倍数，至少十二加三倍 w。若有修正，则三倍 t 加超过四的修正度不小于 r 减四，故 w 正时至少六加三倍 w。固定的十二单位补足余项。w 为零时回到基本费用。

同一点只收一次固定项。特别是 r 达到22时，四个门槛合计另收十二，恰好回到第744篇对最高一级的收费。

## 核验范围

Lean 证明任意自然数度数和副本重数下的分段不等式。第679、689篇提供图论输入。

枚举度数至60，将修正度从零增加到度数加四，求两类端点的最小支出。

## 分段边界与余量

枚举度数至60，将修正度从零增加到度数加四，求两类端点的最小支出。

        r    tails    required    no fix     fixed    extra
        0        0           0         0        12       12
        1        0          12        12        12        0
        8        0          12        12        16        4
       11        0          12        12        19        7
       12        0          12        12        20        8
       13        1          15        15        21        6
       14        1          15        15        22        7
       15        1          15        15        23        8
       16        2          18        18        24        6
       18        2          18        18        26        8
       19        3          21        21        27        6
       21        3          21        21        29        8
       22        4          24        24        30        6
       23        4          24        24        31        7
       24        4          24        24        32        8
       25        4          24        27        33        9
       28        4          24        30        36       12
       60        4          24        60        68       44

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P796.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S796
    def tails (r : Nat) := (if 13 <= r then 1 else 0)+(if 16 <= r then 1 else 0)+
      (if 19 <= r then 1 else 0)+(if 22 <= r then 1 else 0)
    theorem threshold (r : Nat) : 0 < tails r  ->  10+3*tails r <= r := by
      unfold tails
      split <;> split <;> split <;> split <;> omega
    theorem price (r c t : Nat) (u : r <= 3*t+c) (b : 0 < r  ->  c=0  ->  4 <= t) :
        (if 0 < r then 12 else 0)+3*tails r+
          (if 0 < tails r  /\  0 < c then 6 else 0) <=
        3*t+(if 0 < c then 12 else 0)+(c-4) := by
      have p := threshold r
      repeat' first | split | omega
    #print axioms threshold
    #print axioms price
    end S796

