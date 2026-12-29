# 重顶点不能只在覆盖内部连边

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在严格稀疏区间，度数超过半距的每个顶点都必须接触低度点。证明使用独占行的全部相消成本。

## I　矩形消去与小覆盖

用第701篇记号，假设四倍 t 小于 g 的平方。令 W 为重顶点集，大小 w，令 a 是严格大于半距的最小整数。由覆盖定理，L 是独立集。因重顶点度数总和至少 wa 而总度小于 g 的平方的一半，故 w 小于 g。

设 i 为一个没有交叉邻点的重顶点。第702篇的核字 K_i 在 L 为零，因长度限制只能全零。于是每个独占行都必须把 i 的整行消去。这一步同时使用延拓存在和零延拓唯一性。

## 把消耗放回列上

至少 g 减 w 个独占行各需从 L 提供至少 a 个一。不同独占行不共用 L 列，因为它们已经共用 i。故 L 的总度至少为第一项。W 与 L 的总度可以直接相加，即使一条跨边在两端各被计一次。

    2t >= (g-w)a + wa = ga > g^2/2

矛盾证明每个重顶点都必需保留。特别地，这个特定覆盖按包含关系极小。一般顶点覆盖中，冗余的大度顶点可能存在，不能省略相消论证。

## 核验范围

Lean 验证总度的两个不交来源及相消带来的矛盾。

固定 g 为58，取内部度所允许的最小重根，列出假设它不存在交叉邻点时的最低费用。

## 无交叉邻点的最低代价

固定 g 为58，取内部度所允许的最小重根，列出假设它不存在交叉邻点时的最低费用。

      w  root    inside sum    outside sum    total
     31    30           930            810     1740
     32    30           960            780     1740
     33    30           990            750     1740
     34    30          1020            720     1740
     35    30          1050            690     1740
     36    30          1080            660     1740
     37    30          1110            630     1740
     38    30          1140            600     1740
     39    30          1170            570     1740
     40    30          1200            540     1740
     41    30          1230            510     1740
     42    30          1260            480     1740
     43    30          1290            450     1740
     44    30          1320            420     1740
     45    30          1350            390     1740
     46    30          1380            360     1740
     47    30          1410            330     1740
     48    30          1440            300     1740
     49    30          1470            270     1740
     50    30          1500            240     1740
     51    30          1530            210     1740
     52    30          1560            180     1740
     53    30          1590            150     1740
     54    30          1620            120     1740
     55    30          1650             90     1740
     56    30          1680             60     1740
     57    30          1710             30     1740

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P703.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S703
    theorem short (g w a t : Nat) (p : g < 2*a)
        (q : w*a <= 2*t) (r : 4*t < g*g) : w < g := by
      apply Nat.lt_of_not_ge
      intro b
      have z := Nat.mul_le_mul (show g <= w by omega) (show g <= 2*a by omega)
      rw [Nat.mul_left_comm w] at z
      omega
    theorem essential (g w a t u v : Nat) (p : g < 2*a)
        (s : w < g) (r : 4*t < g*g)
        (i : w*a <= u) (j : (g-w)*a <= v) (h : u+v=2*t) : False := by
      have e : (g-w)*a+w*a=g*a := by rw [<- Nat.add_mul]; congr 1; omega
      have z := Nat.mul_le_mul_left g (show g <= 2*a by omega)
      rw [Nat.mul_left_comm g] at z
      omega
    #print axioms short
    #print axioms essential
    end S703

