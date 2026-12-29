# 守恒式的余量控制异常度尾部

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在全偶分支，记 b 为偏离1540的非边数，s 为所有偏差端点的数目。第666篇证明 b 不小于 s。我们进一步证明，每点异常度超过四的部分求和，至多为六倍 b 与 s 的差。该估计容许正负偏差在同一个角内抵消。

## 1　分开两种损失

将每个异常对作为权重 e 减1540的边，放入唯一中心的邻域。在中心 y 的角图中记边数 t，非零加权度点数 l，另有 n 个非孤立点加权度为零。以 I 表示 l 为正的指示量，令 u 为局部余量。

    u=t-n-I >= 0       l <= 2I+2u

因为零和点的普通度至少二，握手公式给出以上两式。对每个活动点 v，记它在各角图作为零和点的次数为 z(v)。由第666篇的双向守恒，作为非零流点出现的次数恰为以 v 为中心时的 l(v)。故有

    g(v)=I(v)+z(v)-1 >= 0       b-s=sum u + sum g

式中 g 只对活动点求和，u 遍及所有中心。正流中心必为活动点，孤立于偏差图的中心也可能有相消的角，不能忽略其 u。

## 2　局部度数截断

将非零流点的普通度截到二，零和点截到三。记所有截去量为 E。若 E 正，至少一个点的截后度比最低要求多一，所以截后总度至少 l 加二倍 n 再加一。若 l 至少一，这足以支付二倍 n 加二，若 l 为零只需支付二倍 n。

    E <= 2u

若 E 为零直接成立。把零和点也截到二会使 l 为一时缺少这一单位，因此不能用同一证明。

## 3　逐点重组

把截去量按端点而非中心重排，得 E_v。异常度 r(v) 是所有角图中这一点普通度的总和。由第一节

    r(v) <= 2l(v)+3z(v)+E_v <= 4+4u(v)+3g(v)+E_v

右侧除四外各项非负。求和并用第二节得

    sum_v max(r(v)-4,0) <= 6(b-s)

所以若 b 等于 s，任何异常度均至多四。对 k 至少四，度数超过 k 的点数乘 k 减三至多六倍余量。这一估计在支撑接近边数时比单独使用度数和更有力。

## 4　验证

Lean 检查截断后的预算与逐点合并，程序另枚举小角图。守恒式的几何来源沿用第666篇，不假定任意加权图都服从它。

## 角图的截断成本

枚举至多五点的单位正负权图，孤点删除后按局部余量分组。

       v  slack    maxE    paid     count
       2      0       0       0         2
       3      0       0       0        12
       3      1       0       2         6
       3      2       0       4         2
       4      0       0       0        30
       4      1       1       2       144
       4      2       2       4       200
       4      3       2       6       150
       4      4       2       8        48
       4      5       4      10        64
       5      0       0       0       240
       5      1       2       2      1200
       5      2       3       4      4790
       5      3       4       6      7330
       5      4       4       8     10854
       5      5       6      10     12052
       5      6       7      12     11040
       5      7       8      14      6480
       5      8       9      16      1560
       5      9      10      18       102

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P686.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S686
    def flag (l : Nat) := if l=0 then 0 else 1
    theorem localCost (l n t E clipSum : Nat)
        (total : 2*t=E+clipSum) (lo : l+2*n <= clipSum)
        (pay : E>0  ->  l+2*n+1 <= clipSum) :
        n+flag l <= t  /\  E <= 2*(t-n-flag l)  /\ 
        l <= 2*flag l+2*(t-n-flag l) := by
      unfold flag
      split <;> omega
    theorem point (l n r e u : Nat)
        (one : l <= 2*flag l+2*u)
        (charge : r <= 2*l+3*n+e)
        (active : 1 <= flag l+n) :
        r-4 <= 4*u+3*(flag l+n-1)+e := by
      unfold flag at *
      by_cases h : l = 0 <;> simp [h] at * <;> omega
    theorem sumCost (b s gaps localSlack excess total : Nat)
        (a : b=s+gaps+localSlack)
        (c : excess <= 2*localSlack)
        (t : total <= 4*localSlack+3*gaps+excess) :
        total <= 6*(b-s) := by omega
    theorem high (r k h b s : Nat) (a : h*(k-3) <= r) (c : r <= 6*(b-s)) :
        h*(k-3) <= 6*(b-s) := by omega
    #print axioms localCost
    #print axioms point
    #print axioms sumCost
    #print axioms high
    end S686

