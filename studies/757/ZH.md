# 截断两侧的根度禁区

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若奇表总数至多1206，则方向度低于十二的点，其奇表度要么很大，要么必须有许多零行邻点。截断以上的统一下限为72。

## I　运输奇偶与局部消去

设 R 至多2412。记 x 的奇表度 k，方向度 d，零行邻点数 z。若 k 大于 d 加54，因度数为偶有 k 至少56。第756篇中两类价格均至少112。

    6384 <= R+56k       k>=72

若 k 至多 d 加54，不发生截断。展开两类费用时保留 z 的系数，移去含负号的项。

    3306+k+z(k+2d) <= R+57d+58z

## 零行的必要性

当 d 至多十时，右边的前两项至多2982，故 z 正且 k 加二倍 d 小于58。对于较大 d 不能直接沿用这一推论，后面将改对方向邻接数收费。

## 核验范围

Lean 检查截断侧的偶数进位及另一侧的精确改写。

从未化简的不等式枚举全部允许的根度和零行数，报告低段上限、高段起点与低段最少零行数。

## 逐方向度的两端

从未化简的不等式枚举全部允许的根度和零行数，报告低段上限、高段起点与低段最少零行数。

       d   last low     first high      min zero
       0         40             72            16
       2         38             72            16
       4         36             72            15
       6         34             72            14
       8         32             72            14
      10         30             72            12
      12         28             72            11
      14         26             72             7
      16         24             72             0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P757.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S757
    theorem large (R k z : Nat) (r : R <= 2412) (a : z <= 57)
        (p : k%2=0) (q : 112*z+112*(57-z) <= R+56*k) : 72 <= k := by omega
    theorem normal (R k d z : Nat) (p : d <= k) (a : z <= 57)
        (q : z*(2*k+d)+(57-z)*(58+k-d) <= R+56*k) :
        3306+k+z*(k+2*d) <= R+57*d+58*z := by
      have h : z*(58+k-d) <= 57*(58+k-d) := Nat.mul_le_mul_right _ a
      have h' : z*d <= z*(58+k) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.sub_mul] at q
      simp only [Nat.mul_sub,Nat.mul_add,Nat.mul_left_comm z 2] at q h h' |-
      omega
    #print axioms large
    #print axioms normal
    end S757

