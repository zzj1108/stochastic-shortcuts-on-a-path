# 有限列集上的核字与内部度

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在57度摩尔图上，重量58的邻接核字支撑独立。任意更重核字的重量余量控制其诱导最大度及三重以上的外部接触。

## I　矩形消去与小覆盖

设 A 是度 r 的摩尔图邻接，r 为三、七或57。二元核字支撑 K，大小 n。任取其中的 x，内部度为 q。对每个邻点 y，记 i_y 为它在 K 中的度。因核条件，各 i_y 为正偶数。

K 中除 x 及其邻点外的每个点从 x 出发有唯一二步路。每条中间方向扣除返回根的那一项，故

    n-1-q = sum_y (i_y-1)
    n-(r+1) = q + sum_y (i_y-2)

这同时证明最小距离及其等号性质。若余量为二，内部度只能为零或二。为零的根恰有一个方向接触四点，为二的根所有方向都只接触两点。

对 x 求和，设 e 为内部边数，i_y 现在遍历全图。外部四重接触每个耗费八个单位。因此靠近最小重量时高重接触数可单独控制。

    n(n-r-1) = 2e + sum_y i_y(i_y-2)

## 核验范围

Lean 核验分层计数和两次求和后的余量恒等式。

对三度实例穷举核字，对七度实例用二元消元生成一组核基及两两和，检查每个根。

## 小图核字的全部局部型

对三度实例穷举核字，对七度实例用二元消元生成一组核基及两两和，检查每个根。

     degree   size   internal degree    excess    roots
          3      4                 0         0       20
          3      6                 2         0       60
          7      8                 0         0      768
          7     10                 0         2      336
          7     10                 2         0      604
          7     12                 0         4      484
          7     12                 2         2      896
          7     14                 0         6      344
          7     14                 2         4      452
          7     14                 4         2       16
          7     16                 0         8      100
          7     16                 2         6      272
          7     16                 4         4       44
          7     18                 0        10       24
          7     18                 2         8       96
          7     18                 4         6       24
          7     20                 0        12       24
          7     20                 2        10      112
          7     20                 4         8       24
          7     22                 2        12       20
          7     22                 6         8        2

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P708.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S708
    theorem layers (r n q rest : Nat) (h : n=1+q+r+rest) :
        n-(r+1)=q+rest  /\  r+1+q <= n := by omega
    theorem two (q rest : Nat) (h : q+rest=2) (p : q%2=0) :
        (q=0  /\  rest=2)  \/  (q=2  /\  rest=0) := by omega
    theorem total (n r e high rem : Nat)
        (h : n*(n-r-1)=2*e+rem) (q : 8*high <= rem) :
        2*e+8*high <= n*(n-r-1) := by omega
    #print axioms layers
    #print axioms two
    #print axioms total
    end S708

