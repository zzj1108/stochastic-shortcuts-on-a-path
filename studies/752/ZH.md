# 方向二步路的无碰撞展开

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在每个根 z，从邻点沿方向边再走一步，除去返回根的路，其余终点全部不同。这给出 FD 行重的精确公式及 V 行重的交叠修正。

## I　运输奇偶与局部消去

沿用第751篇的 H、D、V，方向矩阵 D 对称。对每点 z，以 k、d 记 H、D 的度，c、t 分别是所有原图邻点的 k、d 之和。方向为奇说明该原图边对应的角内至少有一个 H 伙伴。不同方向不共享同一伙伴，所以 d 不超过 k。

考察 AD 在 z 的行。回到 z 的恰有 d 条，因偶性全部消失。其他终点均不邻 z。若两个中间点到达同一终点，便与 z 构成四圈。故余下 t 减 d 个位置各出现一次。

    wt(AD_z) = t-d             wt((FD)_z) = t

## 与奇表的交集

D 的行与上述远端集合不交。令 a 为远端中同时邻接 z 于 H 的个数。得到精确的行重 v 与两个可用的下界。

    v+2a=k+t         v>=d         v>=abs(k-t)

因此 V 零行必有 d 为零且 k 等于 t。反过来仅有两个数相等仍不够，还需两组远端逐点相同。

## 核验范围

Lean 核验不重复终点的共同邻点推理及交叠等式。

在小图枚举由若干五圈异或得到的方向图，比较路径和与矩阵行重。

## 真实二步路的读数

在小图枚举由若干五圈异或得到的方向图，比较路径和与矩阵行重。

      degree   cycles used   max returns    sum t   sum weights
           3             1             2       30           30
           3             2             2       36           36
           3             3             2       54           54
           3             4             2       48           48
           3             5             2       54           54
           3             6             2       36           36
           3             7             2       54           54
           3             8             2       36           36
           7             1             2       70           70
           7             2             0        0            0
           7             3             2       70           70
           7             4             0        0            0
           7             5             2       70           70
           7             6             2      140          140
           7             7             2       70           70
           7             8             2      140          140

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P752.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S752
    theorem collision {\u03b1 : Type} (N : \u03b1  ->  \u03b1  ->  Prop) (z y u v :
         \u03b1)
        (one : forall  a b, N z a  ->  N a y  ->  N z b  ->  N b y  ->  a=b)
        (a : N z u) (b : N u y) (c : N z v) (e : N v y) : u=v :=
      one u v a b c e
    theorem weight (k d t a v : Nat) (h : v+2*a=k+t)
        (i : a <= k) (j : a+d <= t) :
        d <= v  /\  k <= v+t  /\  t <= v+k  /\  (v=0  ->  d=0  /\  k=t) := by omega
    #print axioms collision
    #print axioms weight
    end S752

