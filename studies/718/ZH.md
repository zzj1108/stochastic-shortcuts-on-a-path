# 利用核字的奇偶性削减方向预算

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

覆盖余量控制外部方向图总度的系数可以从 g 加一减到 g 的一半加一，其中 g 是58减覆盖大小，假定 g 至少二。

## II　奇表的自适应覆盖

沿用第709篇。K_i 是覆盖点 i 的交叉列核字，重量58加 r，在覆盖内部有 a 个缺位。由于 A 度数为奇，核字重量必为偶数，故 r 为零或至少二。交叉度为 g 加 r 加 a。

把外部方向边的两个方向各配给一条不同的跨边。记第 i 列收到的数量为 p。若 r 为零，核字支撑独立，所配的外端点还须邻接覆盖。因此它至少邻接一个缺位所对应的点。第708篇说明每个缺位至多邻接两个核字点。

    r=0  ==>  p <= 2a

若 r 至少二，仅用 p 至多为交叉度，便有统一式。分母二来自最小正重量余量，不能对缺位也直接假设为偶数。

    2p <= (g+2)(r+a)      4h <= (g+2)(B-wg)

这里 h 是外部方向边数，B 是奇表数。以 w 为29、B 为870为例，外部方向总度上限从870降至449。

## 核验范围

Lean 核验两种缺损在同一斜率下的上界及其线性合并。

以29点覆盖为例，遍历重量余量为零、二或四时的缺位。

## 不同缺损的最大可用量

以29点覆盖为例，遍历重量余量为零、二或四时的缺位。

     excess   missing   crossing    usable    doubled cap
          0         0         29         0              0
          0         1         30         2             31
          0         2         31         4             62
          0         3         32         6             93
          0         4         33         8            124
          0         5         34        10            155
          0         6         35        12            186
          0         7         36        14            217
          0         8         37        16            248
          0         9         38        18            279
          2         0         31        31             62
          2         1         32        32             93
          2         2         33        33            124
          2         3         34        34            155
          2         4         35        35            186
          2         5         36        36            217
          2         6         37        37            248
          2         7         38        38            279
          2         8         39        39            310
          2         9         40        40            341
          4         0         33        33            124
          4         1         34        34            155
          4         2         35        35            186
          4         3         36        36            217
          4         4         37        37            248
          4         5         38        38            279
          4         6         39        39            310
          4         7         40        40            341
          4         8         41        41            372
          4         9         42        42            403

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P718.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S718
    theorem charge (g r a p : Nat) (h : 2 <= g) (par : r%2=0)
        (one : r=0  ->  p <= 2*a) (all : p <= g+r+a) :
        2*p <= (g+2)*(r+a) := by
      rw [Nat.add_mul]
      by_cases b : r=0
      * have l := Nat.mul_le_mul_right (r+a) h
        omega
      * have l := Nat.mul_le_mul_left g (show 2 <= r+a by omega)
        omega
    theorem add (g p q x y : Nat) (a : 2*p <= (g+2)*x)
        (b : 2*q <= (g+2)*y) : 2*(p+q) <= (g+2)*(x+y) := by
      rw [Nat.mul_add (g+2)]
      omega
    #print axioms charge
    #print axioms add
    end S718

