# 有序删点的单端检验

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

当权重总和不超过顶点数时，删点不等式若在起始集大小的右端失败，则在整个区间失败。

## V　副本关联与零副本障碍

起始集大小为 s，逐点删除当前度小于 k 的点，取任意长度 x 的删除前缀。按第741篇，前缀到起始集的边与前缀内的边各计一次，总数至少为 x 乘58减 k 的差。

在起始集取权二，前缀取权一。由第742篇，设 n 为3250，定义

    v=2s+x      G=n(233-4k)-115v      W=n(4s+x)-v^2
    x G^2 <= 225(n-x) W      if G>0

## 在起始集方向的差分

把 s 增大到 t，写 w 为二倍 t 加 x。方差增量恰为 w 减 v 乘以二倍 n 减 w 减 v。因而 w 至多 n 时方差不降，而 G 不增。在 t 处检验 G 正及严格反向不等式即足够。

这里没有假定关于 x 的单调性。若能删去更多点，就能截取这个恰好长 x 的前缀。

## 核验范围

Lean 在自然数上证明方差单调性和严格排除的反向传递。

固定起始数，寻找第一处严格违反，输出该步之前的可允许上限。

## 四个门槛的最大前缀

固定起始数，寻找第一处严格违反，输出该步之前的可允许上限。

          s      k13      k16      k19      k22
        900       43       53       69       93
       1000       51       65       86      121
       1050       57       73       97      139
       1078       60       77      104      150
       1079       60       77      104      151
       1080       60       77      104      151
       1081       60       77      105      152
       1082       60       78      105      152
       1084       60       78      105      153
       1088       61       79      106      155
       1095       61       80      108      158
       1110       63       82      112      166
       1135       66       87      119      179

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P792.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S792
    def W (s x : Nat) := 3250*(4*s+x)-(2*s+x)*(2*s+x)
    def G (s x k : Nat) := 3250*(233-4*k)-115*(2*s+x)
    def fails (s x k : Nat) : Prop :=
      225*(3250-x)*W s x < x*(G s x k*G s x k)
    theorem variance (s t x : Nat) (h : s <= t) (b : 2*t+x <= 3250) :
        W s x <= W t x := by
      let v := 2*s+x
      let w := 2*t+x
      have p : w*w <= v*v+6500*(w-v) := by
        calc
          w*w = (v+(w-v))*(v+(w-v)) := by
            rw [Nat.add_sub_of_le (show v <= w by unfold v w; omega)]
          _ = v*v+(v+(v+(w-v)))*(w-v) := by
            simp only [Nat.add_mul, Nat.mul_add,Nat.mul_comm (w-v) v]
            omega
          _ <= _ := Nat.add_le_add_left (Nat.mul_le_mul_right _
            (show v+(v+(w-v)) <= 6500 by unfold v w; omega)) _
      unfold v w at p
      unfold W
      omega
    theorem back (s t x k : Nat) (a : s <= t) (b : 2*t+x <= 3250)
        (p : fails t x k) : fails s x k := by
      have c : G t x k <= G s x k := by unfold G; omega
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (variance s t x a b))
        (Nat.lt_of_lt_of_le p (Nat.mul_le_mul_left x (Nat.mul_le_mul c c)))
    #print axioms variance
    #print axioms back
    end S792

