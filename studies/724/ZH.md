# 每个活动列的投影需求与总度供给

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

方向全零时，各点的列重代价 k 乘58减 k 的正部之和至多为 k 与内部原图度的乘积和。

## III　零方向支撑与列重

令 M 等于 AH。因方向零，H 等于 M 加转置，故 M 的非零位置都在 U 乘 U。第711篇给出每个 M 列的重量至少为相应的需求。若 k 超过58则只要求零。

对同一个矩阵改按行计数。U 中的第 z 行是 z 所有原图邻点的 H 行之异或，重量不超过输入总和。各行相加时，点 i 的 H 度只在它的 q(i) 个内部邻点被收取。

    sum_U k(58-k)_+ <= wt(M) <= sum_U kq

这一步保留了高内部度点供给更多输入的事实。把 q 一律换成57，会丢掉小支撑时最重要的限制。程序也列出支撑条件失败的输入，最后一列为零时不能直接应用限制供给。

## 核验范围

Lean 检查正部截断与列表求和的单调性。

对小图上给定的若干对称非边集合，直接比较投影需求、全图供给和限制供给。

## 对称差的支撑核对

对小图上给定的若干对称非边集合，直接比较投影需求、全图供给和限制供给。

     degree    edges   demand   full   restricted   inside
          3        1        6      6            0        0
          3        2       10     12            0        0
          3        3       12     18            0        0
          3        6       18     36           12        0
          3       10       21     60           38        0
          3       15       24     90           90        1
          3       20       18    120          120        1
          3       30        0    180          180        1
          7        1       14     14            0        0
          7        2       26     28            2        0
          7        3       36     42            2        0
          7        6       54     84            8        0
          7       10       70    140           16        0
          7       15      105    210           26        0
          7       20      140    280           36        0
          7      525        0   7350         7350        1
          7     1050        0  14700        14700        1

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P724.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S724
    theorem clip (k r a : Nat) (h : k*r <= a+k*k) :
        k*(r-k) <= a := by
      rw [Nat.mul_sub]; omega
    theorem monotone (xs : List Nat) (f h : Nat  ->  Nat)
        (q : forall  x  in  xs, f x <= h x) :
        (xs.map f).sum <= (xs.map h).sum := by
      induction xs with
      | nil => simp
      | cons x t ih =>
        have a := q x (by simp)
        have b := ih (fun x h => q x (by simp [h]))
        simp only [List.map_cons,List.sum_cons]
        omega
    #print axioms clip
    #print axioms monotone
    end S724

