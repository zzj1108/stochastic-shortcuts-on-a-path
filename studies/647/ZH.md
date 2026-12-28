# 非零奇偶矩阵的两个方向与列重禁区

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若每条非边的交换总数与偶置换数同奇偶，且至少有一对经过奇数个彼得森副本，非零行支撑须同时容纳邻接矩阵的两个二元特征空间中的向量。本文给出两种局部距离估计和一个列重缺口。

## 1　交换式的非对称部分

X 是假设的参数 (3250,57,0,1) 简单图，A 是其邻接矩阵。Z 在非边上记录副本重数模二，其他项为零。以 U 记 Z 的非零行集，u 为其大小。以下矩阵计算都在二元域。第640篇用逐表奇偶一致推出中间一式。

    A^2 = A + J        Z = AZ + ZA        ZJ = JZ = 0

最后一式因为每个副本在每点贡献六个远点。设 M 为 AZ。它在 U 以外的列为零，且由 M 加转置等于 Z 可知行也为零。

    AM = M        MA = 0

第一式由 A 的平方直接得到。将交换式左乘 A 即得第二式。M 在边上为零，因为一个副本若同时含边的一端和另一端的某个其他邻点，也必含中点，每次恰贡献两个这样的邻点。对角项也为零。

## 2　两种距离估计

若向量的支撑为 D，且被 A 固定或被 A 消去，则 D 外每点在 D 内有偶数邻点。取 D 内一点 x 和它在 D 内的 a 个邻点。其余 57 减 a 个邻点必须各自接触另一个 D 内点，所得点因无三圈和四圈而互异且未被计入。故非空 D 至少58点。

在核中还能加上 a。每个内部邻点也需要第二个内部邻点，新增的点仍全部互异。所以重量恰58的核向量必须支撑于独立集。固定向量恰58时，每个内部点在 D 内的度为奇数，且每个外点至多接触两个内部点。最后一条因任取一个被接触的点作根时没有多余位置。

## 3　双向都活动的点

记 k 为 Z 第 x 列重，q 为 x 在 U 中的度。M 在 x 的行与列的对称差恰有 k 点。两者皆非空时，并集大小至少为 58 加 k 的一半。它们避开 x 及其邻点，所以

    u >= 59 + q + k/2

若仅有一方非零，则 k 至少58。特别地，k 小于58的活动点必在两个方向都有贡献。该论证没有把 M 假定为对称矩阵。

## 4　小列如何迫使大内部度

设 B 为 Z 第 x 列支撑。任何不在 U 中的点在 B 内有偶数邻点，因为 M 支撑在 U 上。故每个 B 中的 b 至多有 k 减一个外部邻点。每个这样的邻点要与另一名 B 成员共同接触，且不能重复同一名成员。

    degree_U(b) >= 58-k

此外以 m(y) 记 y 在 B 内的邻点数，计一次和二次有序关联，得到

    wt(M[:,x]) >= sum m(y) - sum m(y)(m(y)-1) >= k(58-k)

## 5　端点与列重区间

由于 M 的对角为零，上式右侧再加一仍不超过 u。若 u 至多216，则每个活动点要么列重为二，要么至少54。事实上所有从4到52的偶数都使乘积至少216。

列重为二时，这两点在 x 的同一方向下，因为每个方向的列重为偶数。它们互不邻接。除共同中点外的112个邻点全部在 U 内，且不同于它们及 x，于是 u 至少115。

## 6　复核

Lean 检查小列度预算、列重禁区和端点计费。程序在三度和七度图的全部二点向量上检验两种投影。二元矩阵恒等式及围长计数由正文证明。

## 列重与内部度

端点支撑、奇邻域以及伙伴所需内部度。

       k    odd>=       u>=    degree>=
       2      112       115         56
       4      216       217         54
       6      312       313         52
       8      400       401         50
      10      480       481         48
      12      552       553         46
      14      616       617         44
      16      672       673         42
      18      720       721         40
      20      760       761         38
      22      792       793         36
      24      816       817         34
      26      832       833         32
      28      840       841         30
      30      840       841         28
      32      832       833         26
      34      816       817         24
      36      792       793         22
      38      760       761         20
      40      720       721         18
      42      672       673         16
      44      616       617         14
      46      552       553         12
      48      480       481         10
      50      400       401          8
      52      312       313          6
      54      216       217          4
      56      112       113          2
      58        0        59          0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P647.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S647
    theorem noShortRow (k : Nat)
        (ks : k <= 57) (p : 57*k <= k*(k-1)) : k = 0 := by
      by_cases h : k = 0
      * exact h
      have a := Nat.mul_le_mul_left k (show k-1 <= 56 by omega)
      rw [Nat.mul_comm 57 k] at p
      omega
     
    theorem rowSupport (k : Nat) (a : 0 < k) (b : k <= 57)
        (inside outside : Nat) (i : inside + outside = 57)
        (j : outside <= k-1) : 58-k <= inside := by omega
     
    theorem block (s k u : Nat) (h : k * (58-k) <= s)
        (j : s+1 <= u) : k*(58-k)+1 <= u := by omega
     
    theorem smallSupport : forall  i : Fin 26,
        216 <= (2*i.val+4)*(58-(2*i.val+4)) := by decide +kernel
     
    theorem largeRow (u k : Nat) (a : u <= 216) (b : k >= 4)
        (c : k % 2 = 0) (d : k*(58-k)+1 <= u) :
        54 <= k := by
      by_cases h : k >= 54
      * exact h
      let i : Fin 26 := <(k-4)/2, by omega>
      have r : 2*i.val+4 = k := by dsimp [i]; omega
      have t := smallSupport i
      rw [r] at t
      omega
     
    theorem pairCount (w u : Nat) (c : w = 112)
        (d : w+3 <= u) : 115 <= u := by omega
     
    theorem zeroProduct (a b c : Bool) :
        ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by cases a <;> cases b <;> cases c <;>
         decide
    #print axioms noShortRow
    #print axioms rowSupport
    #print axioms block
    #print axioms smallSupport
    #print axioms largeRow
    #print axioms pairCount
    #print axioms zeroProduct
    end S647

