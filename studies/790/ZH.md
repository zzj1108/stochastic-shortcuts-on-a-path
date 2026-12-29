# 中心邻接计数的有限总体方差

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

对小中心集保留精确的二步矩可降低联合方差上界。新的替代多项式在整个非负区间递增。

## IV　全偶表的谱约束

沿用第789篇并记 n 为3250，s、c 分别为 S、C 的大小。令 e 为 C 内有向边数。由 A 的平方等于56倍单位阵减 A 加全一阵，中心邻接数 a 在减去均值后满足

    n ||a*||^2 = n(56c-e+c^2)-57^2 c^2 <= (56n+c)c

比第736篇的64倍界节省至少 c 乘八倍 n 减65倍 c 的差。大集合可取两者较小值。本次用到的临界中心集远小于400。

## 与协方差一起代入

对 q 保留 V 等于64s乘 n 减 s 的差。由第735篇和第736篇，取正的 g 和中心上界 D 后有

    g=n(57-k)-57s      D=floor(nV/(V+g^2)) >= c
    n ||(q+a)*||^2 <= p(D)=V+(56n+D)D+2[n(k-1)+s]D

代入 D 的每项系数非负。任意 x 点集合上，总和乘 n 再减57倍的 s 加 D 乘 x，若为正，其平方至多 x 乘 n 减 x 再乘 p。该步骤允许两种邻接计数相关。

## 核验范围

Lean 校验整数化矩的消项、改进条件与联合上界的单调性。

在门槛五处计算整数中心上界及其方差节省。

## 中心项的改进量

在门槛五处计算整数中心上界及其方差节省。

         s       D      previous        revised       saving
      1000      36       7405056        6553296       851760
      1500      76      15438336       13837776      1600560
      1800     118      23652864       21489924      2162940
      1900     138      27485184       25135044      2350140
      2000     163      32203584       29692569      2511015
      2049     177      34810944       32245329      2565615
      2050     177      34810944       32245329      2565615
      2100     194      37943296       35345636      2597660
      2117     200      39040000       36440000      2600000
      2118     200      39040000       36440000      2600000
      2119     201      39222336       36622401      2599935
      2228     247      47471424       45015009      2456415

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P790.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S790
    theorem cancel (c e : Int) :
        3250*(56*c-e+c*c)-3249*(c*c)=182000*c+c*c-3250*e := by omega
    theorem saving (c : Int) :
        64*(c*(3250-c))-(182000+c)*c=c*(26000-65*c) := by
      simp only [Int.mul_sub,Int.add_mul,Int.mul_assoc,Int.mul_left_comm c 65]
      omega
    def p (v u c : Nat) := v+(182000+c)*c+2*u*c
    theorem monotone (v u c D : Nat) (a : c <= D) : p v u c <= p v u D := by
      have b := Nat.mul_le_mul (Nat.add_le_add_left a 182000) a
      have e := Nat.mul_le_mul_left (2*u) a
      unfold p
      omega
    #print axioms cancel
    #print axioms saving
    #print axioms monotone
    end S790

