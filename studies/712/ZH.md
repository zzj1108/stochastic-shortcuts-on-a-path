# 支撑外的一行如何分解成闭邻域

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

方向图对称时，支撑外任意行的 AH 由一组互不重复的方向终点的闭邻域异或给出。方向终点数可以直接相加。

## II　奇表的自适应覆盖

令 A 为57度摩尔图邻接，H 为奇表图，U 为其活动集。D 为 AH 在原图边上的限制，假设 D 对称。其行度 d 为偶数，且不超过同点 H 度 k，因为每个方向都要占用一个不同的奇表伙伴。故 D 也支撑在 U 上。

取 z 在 U 外。第655篇的等式在该行只剩下下式，其中 F 为单位阵加 A。

    (AH)_z = (AD)_z F

沿 z 的邻点 i 再走一条 D 边。这条边不能返回 z。不同 i 不可能到达同一终点，否则有四圈。令 Y 为所有这些终点，则该行是第711篇的闭邻域奇性向量。

    t = card(Y) = sum_{i adjacent z} d(i)

若 z 在 U 内，返回根的路和额外 H 项都会干扰推导，故下篇只在外部使用本式。

## 核验范围

Lean 核验二元行等式与列表上的奇偶提取。

在小摩尔图中逐个选根并取不经过根的基本圈，复核方向端点不重合及闭邻域展开。

## 方向两步路的直接核对

在小摩尔图中逐个选根并取不经过根的基本圈，复核方向端点不重合及闭邻域展开。

     degree     roots     cycles    checks    largest
          3        10          4        40          4
          7        50        120      6000          4

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P712.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S712
    def parity : List Bool  ->  Bool
     | [] => false
     | x::xs => x ^^ parity xs
    theorem pair (x : Bool) (xs : List Bool) :
        parity (x::x::xs)=parity xs := by cases x <;> simp [parity]
    theorem read (a b c d e : Bool)
        (h : (a ^^ b ^^ c) = (d ^^ e)) (p : a=false)
        (q : c=false) (s : d=false) : b=e := by
      subst a; subst c; subst d; simpa using h
    #print axioms pair
    #print axioms read
    end S712

