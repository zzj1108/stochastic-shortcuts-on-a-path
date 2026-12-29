# 零行的强制奇表与逆向读数

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

V 的零行在每个相邻中心都精确复制其方向邻域。一次复制给出完整的位置约束，也能从所有局部复制反推零行。

## I　运输奇偶与局部消去

固定 z，将其非邻点按唯一共同中心 x 分组。记 H 行在该组的集合为 L(z,x)，记方向图的邻域为 D(x)。第752篇在每组中给出 V 行的非边部分。

    V(z,y)=H(z,y)+D(x,y)       y in N(x) minus z

因 V 在边上读 D，零行必先有 d(z) 为零。因此 z 不在任何相邻中心的方向集合中。每组不得有多余或遗漏位置。

    V_z=0  iff  d(z)=0 and L(z,x)=D(x) for every x adjacent to z

## 逆向只需检查远点

实际上若直接要求完整集合相等，因为 L 不含 z，已经自动排除 D(x,z)。对称性再排除 D(z,x)。所有边坐标、非边坐标与对角同时消失。

令 Z 为所有零行。对任意 x，在 N(x) 内的 H 角图中，Z 的成员两两不邻，且它们与 D(x) 完全相连。这个结论允许不同中心的复制同时计数，因为每个奇表只属于一个中心。

## 核验范围

Lean 检查逐位置恢复和从相同读数推出二元行消失。

在五个及八个带标号的位置上遍历两组输入，按方向数量列出完全复制的方案数及仅重量相同的伪解数。

## 分组恢复的穷举

在五个及八个带标号的位置上遍历两组输入，按方向数量列出完全复制的方案数及仅重量相同的伪解数。

      n, k     exact    same size only
    5,   0         1                 0
    5,   1         5                20
    5,   2        10                90
    5,   3        10                90
    5,   4         5                20
    5,   5         1                 0
    8,   0         1                 0
    8,   1         8                56
    8,   2        28               756
    8,   3        56              3080
    8,   4        70              4830
    8,   5        56              3080
    8,   6        28               756
    8,   7         8                56
    8,   8         1                 0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P753.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S753
    theorem read (h d : Bool) : (h ^^ d)=false  iff  h=d := by
      cases h <;> cases d <;> decide
    theorem rows {\u03b1 : Type} (h d : \u03b1  ->  Bool) :
        (forall  i, (h i ^^ d i)=false)  iff  h=d := by
      constructor
      * intro a
        exact funext fun i => (read _ _).mp (a i)
      * intro a i
        exact (read _ _).mpr (congrFun a i)
    #print axioms read
    #print axioms rows
    end S753

