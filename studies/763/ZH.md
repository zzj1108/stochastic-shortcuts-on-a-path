# 零行复制的全局守恒式

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

方向对称时，所有中心的复制面积之和恰是 V 零行点上的奇表度总和。因此在任意方向活动点集上，可以同时计入本点度和复制面积。

## II　两张图的共同覆盖

设 Z 为 V 的零行集，C 为方向度正的点集。第753篇给出二者不交。每个 x 的原图邻域内恰有 z(x) 个 Z 点，各在该中心接收 d(x) 个奇表伙伴。

    sum_x d(x)z(x) = sum_{a in Z} k(a) <= B

每个接触 Z 的奇表恰有一个端点在 Z，另一端在 C，中心唯一，故右方至多奇表总数。若选任何 C 的子集 Y，本点费用与左方复制费用可同时由二倍奇表数支付。

    sum_Y (k+dz) <= 2B

若把 Y 扩大为含有 Z 点的覆盖，则不能直接沿用该式。后面的证明将截断点与方向活动点分开。

## 核验范围

Lean 在任意有限列表上证明两笔费用可相加的条件。

在两个小模型以互不重叠的零行候选与方向点为输入，直接构造全部复制对并复算总量。

## 方向图的中心计数

在两个小模型以互不重叠的零行候选与方向点为输入，直接构造全部复制对并复算总量。

      degree    candidates    replicated   incidence sum
           3             1             2               2
           3             3             6               6
           3             5            10              10
           7             1             0               0
           7             7             0               0
           7            13             0               0
           7            19             0               0
           7            25            10              10
           7            31            22              22
           7            37            34              34
           7            43            46              46

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P763.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S763
    theorem sumBound (L : List (Nat  x  Nat)) (R a b : Nat)
        (p : (L.map Prod.fst).sum <= a)
        (q : (L.map Prod.snd).sum <= b) (h : a+b <= R) :
        (L.map (fun x => x.1+x.2)).sum <= R := by
      have eq : (L.map (fun x => x.1+x.2)).sum =
          (L.map Prod.fst).sum+(L.map Prod.snd).sum := by
        clear p q
        induction L with
        | nil => rfl
        | cons t ts ih => simp only [List.map_cons,List.sum_cons]; omega
      omega
    #print axioms sumBound
    end S763

