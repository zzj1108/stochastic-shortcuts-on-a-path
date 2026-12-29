# 中心例外与高次数点的联合扣除

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在六百点覆盖中优先纳入全部高次数点，可给其余点的邻接和建立与剩余人数成仿射关系的下界。

## IV　全偶分支的谱与边界

记 b 为全偶时偏离1540的表数，s 为其端点数，k 至少四，r 是异常度，F,C,D 如第736篇。高点定义为 r 大于 k，个数 j。由端点至少一次、握手计数和第732篇得

    j <= J = min(s, floor((2b-s)/k), floor(4(b-s)/(k-3)))

设 J 小于600。由第734篇，从覆盖中除去全部高点，再任取 x 等于600减 j 个轻点组成 Z。非中心点有 F 加 r 至少57。中心点只有 F 至少57减 k 的保证。两者均有

    F + (r-4)_+ + (k-4)1_C >= 53

## 余量不能重复支出

高点与 Z 不交，每个高点已用掉至少 k 减三单位尾量。故轻点上尾量总和至多四倍 b 减 s 的差再扣去这部分。即使把 D 个中心全部记在轻点上也有

    sum_Z F >= (56-k)x + 600(k-3) - 4(b-s) - (k-4)D

当用统一上限替换 b 时，只须向上调整 J 和总尾量。中心数上限仅依赖 s,k。

## 核验范围

Lean 检查两类逐点门槛及总扣除的消元。

枚举轻点的中心资格与度，计算满足资格者所需最小补偿。

## 重叠扣除的最坏值

枚举轻点的中心资格与度，计算满足资格者所需最小补偿。

       k     noncentre    centre    saved per heavy
       4             0         0                1
       5             0         1                2
       6             0         2                3
       7             0         3                4
       8             0         4                5
       9             0         5                6
      10             0         6                7
      11             0         7                8
      12             0         8                9
      13             0         9               10
      14             0        10               11
      15             0        11               12
      16             0        12               13
      17             0        13               14

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P737.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S737
    theorem light (F r : Nat) (h : 57 <= F+r) : 53 <= F+(r-4) := by omega
    theorem centre (F k : Nat) (h : 57 <= F+k) : 53 <= F+(k-4) := by omega
    theorem aggregate (F x j k v u t : Nat) (a : x+j=600)
        (b : 53*x <= F+u+v) (h : u+(k-3)*j <= t) :
        53*x + (k-3)*600 <= F+v+t+(k-3)*x := by
      rw [<- a, Nat.mul_add]
      omega
    #print axioms light
    #print axioms centre
    #print axioms aggregate
    end S737

