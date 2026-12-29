# 覆盖外列的核字延拓与唯一性

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

只要覆盖大小 w 小于 g，覆盖外的每个交叉列就唯一地延拓为全坐标核字。该结论同时控制主块中的重叠。

## I　矩形消去与小覆盖

沿用第701篇的 T 与 J。设 W 是任意顶点覆盖，L 为其补。每个 i 属于 W，在 T 中至少有 g 减 w 行只命中 W 中的 i，因为其余每列至多挡住一次。称这些行为独占行，允许它们另命中 L。

在任意这样的行读取 TJ，所得核字记为 K_i。它在 L 上等于 J 的 i 行限制，因为 L 内没有边。同一 i 的两次读取之差支撑于 W，但非零核字至少重 g。因此读数唯一。交叉行非空时，其重量至少 g 减 w。

## 主块也可由读数恢复

对 i 和 j 的独占行在双边消去式中求值。两行外部部分之间为零，交叉项恰为 K_i 在 j 处的值加原边，以及反向的相同表达式。原边总共出现三次。

    J(i,j)=K_i(j)+K_j(i)   over F2

把 K_i 作为矩阵 K 的行，以 P 表示 W 坐标的嵌入矩阵，便得到全局分解。反向若每条 K 行都是核字，下式自动满足双边消去。这给出了固定覆盖下的参数化，尚未加入摩尔图的非边限制。

    J = P K + K^t P^t

## 核验范围

Lean 从有限布尔坐标验证延拓的相消律和短支撑唯一性推论。

在完全图边点关联矩阵上穷举至六点的全部图，直接检验消去、主块恢复和延拓。

## 小型矩形的延拓测试

在完全图边点关联矩阵上穷举至六点的全部图，直接检验消去、主块恢复和延拓。

      g    admissible J    proper covers    private rows
      2               2                4               4
      3               4               18              36
      4               8               64             216
      5              16              210            1080
      6              32              664            4860

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P702.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S702
    theorem recover (a b c : Bool) (h : (a ^^ b ^^ c)=false) :
        ((a ^^ b) ^^ (a ^^ c)) = a := by
      cases a <;> cases b <;> cases c <;> simp_all
    theorem uniqueWord (g w : Nat) (v : List Bool)
        (dist : v != []  ->  g <= v.length) (outside : v.length <= w)
        (small : w < g) : v=[] := by
      cases v with
      | nil => rfl
      | cons x xs =>
        have u := dist (by simp)
        omega
    theorem crossing (g w i l : Nat) (a : i <= w)
        (b : g <= i+l) : g-w <= l := by omega
    #print axioms recover
    #print axioms uniqueWord
    #print axioms crossing
    end S702

