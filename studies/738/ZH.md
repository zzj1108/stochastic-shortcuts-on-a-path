# 仿射下界与平方根界的一端判据

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

只需检验最小轻点数处的斜率和间隙，就能同时排除所有可能的高点数。

## IV　全偶分支的谱与边界

设 x 至少为正整数 y，至多 n。若有非负斜率 R，正起值 N，且二倍 yR 不小于 N，则

    y[N+R(x-y)]^2 - x N^2 = (x-y)[N(2yR-N)+yR^2(x-y)] >= 0

因此一旦 N 的平方严格大于 y 乘 n 减 y 再乘 p，就有整个区间的严格排斥。证明时先乘 x，再用 n 减 x 至多 n 减 y，最后消去正的 y。

## 对中心估计的应用

第737篇的仿射下界乘 n 再减去第736篇的均值项。取以下参数，其中 b 可取待排除的共同上限。

    y=600-J                R=n(56-k)-57(s+D)
    N=Ry+n[600(k-3)-4(b-s)-(k-4)D]

若通过端点检验，任意选择的高点数都导致超额大于谱界。斜率条件不可从正起值直接省去，例如常数直线在区间前半段可能被反超。

## 核验范围

Lean 证明平方比较及严格间隙沿整个区间传递。

穷举小整数参数，记录端点斜率成立的次数及放弃斜率后失败的次数。

## 离散斜率试验

穷举小整数参数，记录端点斜率成立的次数及放弃斜率后失败的次数。

      base    passes    failures w/o slope
        1      1120                3915
        2      2240                2755
        3      3300                2146
        4      3940                1795
        5      4320                1574
        6      4560                1418
        7      4740                1292
        8      4860                1201
        9      4980                1133
       10      5080                1086
       11      5120                1046
       12      5160                1005
       13      5200                 963
       14      5240                 923

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P738.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S738
    theorem step (y h N R : Nat) (a : N <= y*R+y*R) :
        (y+h)*(N*N) <= y*((N+R*h)*(N+R*h)) := by
      have e : h*(N*N) <= y*(N*(R*h))+y*((R*h)*N) := by
        calc
          _ = N*(N*h) := by ac_rfl
          _ <= (y*R+y*R)*(N*h) := Nat.mul_le_mul_right _ a
          _ = _ := by rw [Nat.add_mul]; ac_rfl
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    theorem propagate (n x y N R p : Nat) (a : N <= y*R+y*R)
        (b : y <= x) (t : 0 < y) (c : y*(n-y)*p < N*N) :
        x*(n-x)*p < (N+R*(x-y))*(N+R*(x-y)) := by
      have s := step y (x-y) N R a
      rw [Nat.add_sub_of_le b] at s
      apply Nat.lt_of_mul_lt_mul_left
      apply Nat.lt_of_lt_of_le _ s
      calc
        y*(x*(n-x)*p) = x*(y*(n-x)*p) := by ac_rfl
        _ <= x*(y*(n-y)*p) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 
        _ (by omega)))
        _ < _ := Nat.mul_lt_mul_of_pos_left c (by omega)
    #print axioms step
    #print axioms propagate
    end S738

