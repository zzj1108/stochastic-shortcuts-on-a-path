# 闭邻域奇性与外部二步路的余量

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在度 r 的直径二摩尔图中，t 个闭邻域的对称差至少含 t 乘 r 加一减 t 的积那么多点。只计所选点外面的奇邻点也有这个下界。

## II　奇表的自适应覆盖

取集合 Y 大小 t，记 m(v) 为邻接 Y 的度，i 为 Y 内部度数之和，a 为 Y 内部 m 乘其前驱之和。记 Y 外的两个相应矩为 p 与 q。由非邻点间唯一中心，

    p = rt-i       q = t(t-1)-i-a

故 Y 外奇邻点数至少为 p 减 q，也就是 t 乘 r 加一减 t 再加 a。闭邻域只在 Y 内改变奇性，不能抹掉这一项。若使用全图的开邻域下界再减 t，将白白损失一个完整的 t。

## 何时可取等

外部下界取等须内部度至多一且外部接触数至多二。闭邻域总量也取等则每个内部度恰为一，因此 Y 诱导完美匹配。反向两条件合起来足够。

在57度时，正偶数 t 不超过56便给出至少112。这一门槛用于区分低价的外部读数与高重量方向集合。

## 核验范围

Lean 核验奇数指示的整数估计与内外矩消元。

三度实例枚举全部子集，七度实例检验至四点的全部子集。

## 小图极值与等号次数

三度实例枚举全部子集，七度实例检验至四点的全部子集。

     degree   t   tested   outside min   closed min   floor
          3   0        1             0            0       0
          3   1       10             3            4       3
          3   2       45             4            4       4
          3   3      120             3            4       3
          3   4      210             0            0       0
          3   5      252             1            4      -5
          3   6      210             0            0     -12
          3   7      120             1            4     -21
          3   8       45             0            4     -32
          3   9       10             1            4     -45
          3  10        1             0            0     -60
          7   0        1             0            0       0
          7   1       50             7            8       7
          7   2     1225            12           12      12
          7   3    19600            15           16      15
          7   4   230300            16           16      16

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P711.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S711
    theorem indicator (m : Nat) : m <= m%2+m*(m-1) := by
      by_cases a : m <= 1
      * omega
      have b := Nat.mul_le_mul_left m (show 1 <= m-1 by omega)
      rw [Nat.mul_one] at b
      omega
    theorem outside (r t i a p q h : Nat) (x : p+i=r*t)
        (y : q+i+a+t=t*t) (z : p <= h+q) :
        r*t+t+a <= h+t*t := by omega
    theorem rangeBound : forall  t : Fin 57, 2 <= t.val  -> 
        112 <= t.val*(58-t.val) := by decide +kernel
    #print axioms indicator
    #print axioms outside
    #print axioms rangeBound
    end S711

