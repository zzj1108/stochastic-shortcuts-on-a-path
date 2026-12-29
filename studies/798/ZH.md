# 无序分离三元组与修正的抵消

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

将每张表上的修正拆成无序三元组的共同贡献。得到带偶数余量的绝对值和奇支撑双重计数。

## V　副本关联与零副本障碍

取两两不邻且没有共同中心的无序三点集。按修订第621篇，沿三角次序复合三次邻域匹配，在57个符号中留下三个指定不动点。更换起点得到共轭置换，反向得到逆置换。去掉指定不动点既不改变二循环数也不改变符号。

对每个这样的三元组记整数 w 为二循环数减偶置换指示量。它对三个非边表作完全相同的贡献，表上诸 w 之和即修正。定义 A 为每个无序三元组只计一次的绝对值总和，F 为奇 w 的个数。

## 两种相消

一张表的绝对值总和减总和的绝对值为正负两侧较小绝对总量的两倍。奇项数减总和奇位为奇项配对数的两倍。记全表两类半差之和分别为 C、J。

    3A=sum abs(delta)+2C       3F=m+2J
    3A >= 2d-m+2C             A,F even

每个非零偶修正至少贡献二，奇修正至少一。由第660篇 m 偶，加上 A 与 F 同奇偶即得末项。

## 核验范围

Lean 对任意整数列表证明绝对值和奇性损失均为非负偶数，并合并三重计数。运输的共轭关系在正文。

穷举给定长度的局部贡献列，检查两种余量并计同时无损者。

## 小规模修正列

穷举给定长度的局部贡献列，检查两种余量并计同时无损者。

      length       tested     max abs loss     max odd loss    exact
           0            1                0                0        1
           1            5                0                0        5
           2           25                2                2       14
           3          125                4                2       35
           4          625                6                4       84
           5         3125                6                4      197
           6        15625                8                6      454
           7        78125               10                6     1031

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P798.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S798
    def mass (L : List Int) := (L.map Int.natAbs).sum
    def oddCount (L : List Int) := (L.map (fun i => i.natAbs%2)).sum
    theorem losses (L : List Int) :
        L.sum.natAbs <= mass L  /\  mass L%2=L.sum.natAbs%2  /\ 
        L.sum.natAbs%2 <= oddCount L  /\  oddCount L%2=L.sum.natAbs%2 := by
      induction L with
      | nil => decide
      | cons a L ih =>
        simp only [mass,oddCount,List.map_cons,List.sum_cons] at ih |-
        omega
    theorem triple (A F C J D d m : Nat) (a : 3*A=D+2*C) (b : 3*F=m+2*J)
        (p : m%2=0) (q : A%2=F%2) (u : 2*d <= D+m) :
        2*d+2*C <= 3*A+m  /\  m+2*J=3*F  /\  F%2=0  /\  A%2=0 := by omega
    #print axioms losses
    #print axioms triple
    end S798

