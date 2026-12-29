# 非零行的闭邻域费用与截断

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若 z 邻接 x 且 V 的 z 行非零，则 z 的两类奇表费用之和至少为112与58加根度差两者的较小值。

## I　运输奇偶与局部消去

沿用第752篇记号，在 z 处取 v 为 V 行重。所有行重为偶，因为 H、D 的行和均为零。令 r 为 k(x) 减 d(x)，即邻点角内超出奇性要求的个数。以 c(z) 计 z 的邻点 H 度和。

    c(z) >= t(z)+r       v <= k(z)+t(z)

当 v 从二至56，V 乘 F 的这一行是 v 个闭邻域的异或。第711篇给其重量至少为 v 乘58减 v 的差。第751篇又说该向量等于 AH 的相应行，重量至多 c(z)。

    c(z) >= v(58-v) >= 112

## 大行重的不同来源

当 v 至少58，直接把 t 与 k 相加。这里需要保留 k(z)，即使 z 本身参与奇表也能使用下式。

    c(z)+k(z) >= min(112,58+r)

当 r 大于54，不能丢掉截断。两个分支限制的对象不同，第一项只看像的重量，第二项看原行重量。

## 核验范围

Lean 核验小行重的整数禁区以及两个分支的统一下界。

遍历每个给定根度差下所有可能的正偶行重，取两类估计的最小共同保证。

## 截断产生的位置

遍历每个给定根度差下所有可能的正偶行重，取两类估计的最小共同保证。

      gap    guarantee    test minimiser
        0           58               58
        4           62               58
        8           66               58
       12           70               58
       16           74               58
       20           78               58
       24           82               58
       28           86               58
       32           90               58
       36           94               58
       40           98               58
       44          102               58
       48          106               58
       52          110               58
       56          112                2
       60          112                2
       54          112                2
      110          112                2

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P754.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S754
    theorem interval : forall  i : Fin 57, 2 <= i.val  ->  112 <= i.val*(58-i.val) 
        := by decide +kernel
    theorem price (v c t k r : Nat) (p : 2 <= v) (even : v%2=0) (a : t+r <= c) (b :
         v <= k+t)
        (j : v <= 56  ->  v*(58-v) <= c) : min 112 (58+r) <= c+k := by
      by_cases h : v <= 56
      * have x : 112 <= v*(58-v) := interval <v,by omega> p
        have y := j h
        omega
      * omega
    #print axioms interval
    #print axioms price
    end S754

