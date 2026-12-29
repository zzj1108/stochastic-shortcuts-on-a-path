# 缺边扰动下的局部稳定性

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

副本内相对完全需求少 r 条边时，至少需要二十减 r 个接触两个或三个副本点的三元组。另有十减 r 的纯外接下界。

## II　副本重叠与奇修正

令 U 是任意分离三元组族。在副本 C 的三十条非边上读 U 的边界。将缺少的需求与其他副本造成的偶数抵消区别开来，先只记录缺边数 r。记 i、x 分别为三个和两个点落在 C 中的项数。

在一星上固定内部面，记相对于全需求还缺的边集为 R。实际需求改变的条数至多为本星缺边数。每个未改变的缺口仍需一项外接三元组。由第805篇的单星估计并相加得

    i+x+r >= 20       x+r >= 10

这些式子不要求副本外的边界为零。若一星取一面并擦去恰好三条剩余边，第一式的单星版本仍为等式，说明每个缺边扣一有时不可改善。

## 核验范围

Lean 证明每星的扰动收费及五项求和。程序检验最坏缺边位置。

在四点星上按擦去的边数分组，枚举内部面并分别记录最小和最大最优价。

## 缺边的最坏位置

在四点星上按擦去的边数分组，枚举内部面并分别记录最小和最大最优价。

     erased    minimum    maximum   min external
          0          4          4              2
          1          3          3              1
          2          2          2              0
          3          1          3              0
          4          2          2              1
          5          1          1              1
          6          0          0              0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P812.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S812
    theorem star (i x r n : Nat) (a : 2 <= n) (b : 4 <= i+n)
        (c : n <= x+r) : 4 <= i+x+r  /\  2 <= x+r := by omega
    theorem sumFive (L : List Nat) (c : Nat) (p : forall  a  in  L, c <= a) :
        c*L.length <= L.sum := by
      induction L with
      | nil => simp
      | cons i t ih =>
        have a := p i (by simp)
        have b := ih (fun j m => p j (by simp [m]))
        simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
        omega
    #print axioms star
    #print axioms sumFive
    end S812

