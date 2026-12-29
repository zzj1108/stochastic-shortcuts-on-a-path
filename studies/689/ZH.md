# 用修正度的尾部替代逐边收费

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

全偶分支中，偏差端点的数量 s 与其中异常度至少22的点数 j 满足四倍两者之和至多十倍副本数加四倍非零修正表数。第679篇对修正数的系数为八。这里的改进来自把守恒余量第二次施于修正本身。

## 1　两套支撑需要区分

每表记 e 为偶运输数，p 为经过非边的彼得森副本数。记修正为 delta，按第680篇有

    delta=1540-e-p

令 r(v) 计 v 处偏离1540的表，c(v) 计 v 处非零修正，u(v) 计含 v 的副本。两类表可能相消。全局用 d 计修正表，a 计其不同端点，P 计所有副本。

## 2　修正自身的守恒

在原图边 xy 上，对 y 其余邻点 z 求 p(xz) 的和。每个计入的副本已含 x,z，所以其唯一共同邻点 y 必在副本内。该和恰好是过 xy 副本数的两倍，反过来亦同。

由第666篇第一项偏差也满足这种守恒，故两者之差 delta 同样满足。应用第686篇，它只使用非零权重的双向和而不限制符号。

    a <= d         sum_v max(c(v)-4,0) <= 6(d-a)

## 3　局部支付方案

对 r 正的点，若 c 为零，则由第679篇交集闭包 u 至少四。每个未修正的偏差又要至少两个副本，所以 r 至多三倍 u 加 c。为了避免分数，将成本乘三并定义

    price(c)=12 [c>0]+2 max(c-4,0)

普通活动点的三倍 u 加价格至少12。若 r 至少22，该和至少24。确实 c 为零时 u 至少八；c 在一至四时 u 至少六；更大时用三倍 u 至少22减 c，所得和至少26加 c。

## 4　总成本与取舍

对所有顶点求和，副本按十点计入。价格总额至多十二倍 a 加十二倍 d 减 a 的差，即十二倍 d。除以三得到

    4(s+j) <= 10P+4d

若修正集中在少数点，高度尾项会增加；若分散开，守恒又限制端点总数。两种费用使用同一个 d 的不同部分。Lean 检查局部与总成本，程序逐一给出各修正度的余量。

## 三个单位制下的尖点成本

固定修正度 c，逐个取满足22门槛的最小副本重数。

       c   price  min u    total    slack
       0       0      8       24        0
       1      12      7       33        9
       2      12      7       33        9
       3      12      7       33        9
       4      12      6       30        6
       5      14      6       32        8
       6      16      6       34       10
       7      18      5       33        9
       8      20      5       35       11
       9      22      5       37       13
      10      24      4       36       12
      11      26      4       38       14
      12      28      4       40       16
      13      30      3       39       15
      14      32      3       41       17
      15      34      3       43       19
      16      36      2       42       18
      17      38      2       44       20
      18      40      2       46       22
      19      42      1       45       21
      20      44      1       47       23
      21      46      1       49       25
      22      48      0       48       24

## 端点与出现次数

右列为逐端点出现计费，前列为加入守恒余量后的上限。

       d      a     bound       old
       1      1        12        24
       2      2        24        48
       3      3        36        72
       4      4        48        96
       5      5        60       120
       6      6        72       144
       7      7        84       168
       8      8        96       192
       9      9       108       216
      10     10       120       240
      11     11       132       264
      12     12       144       288
      13     13       156       312
      14     14       168       336
      15     15       180       360
      16     16       192       384
      17     17       204       408
      18     18       216       432
      19     19       228       456
      20     20       240       480

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P689.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S689
    def price (c : Nat) := (if c = 0 then 0 else 12) + 2*(c-4)
    theorem basic (u c : Nat) (clean : c=0  ->  4 <= u) :
        12 <= 3*u + price c := by
      unfold price
      split <;> omega
    theorem high (r u c : Nat) (charge : r <= 3*u+c)
        (rich : 22 <= r) : 24 <= 3*u+price c := by
      unfold price
      split <;> omega
    theorem total (a d surplus : Nat)
        (s : a <= d) (pay : surplus <= 6*(d-a)) :
        12*a+2*surplus <= 12*d := by omega
    theorem sumCost (s j P d a surplus : Nat)
        (h : 12*(s+j) <= 30*P+12*a+2*surplus)
        (e : a <= d) (q : surplus <= 6*(d-a)) :
        4*(s+j) <= 10*P+4*d := by
      have r := total a d surplus e q
      omega
    #print axioms basic
    #print axioms high
    #print axioms total
    #print axioms sumCost
    end S689

