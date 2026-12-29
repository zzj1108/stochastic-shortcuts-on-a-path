# 逐根总度恒等式与整行估计

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

给定根的奇表度、方向度以及零行邻点数，所有邻点的费用能直接约束全图奇表总数，无需先找一条低度边。

## I　运输奇偶与局部消去

以 k、d 表示根 x 的两度，以 z 表示其57个原图邻点中 V 行消失的个数。令 R 为二倍奇表总数 B。对每名邻点 y 收取 c(y) 加 k(y)。将原图邻接矩阵加上其平方，每个非根点出现一次，根点出现57次。

    A+A^2=56I+J        sum charges = R+56k

由第754、755篇分别代入正行与零行价格，得到

    R+56k >= z(2k+d)+(57-z) min(112,58+k-d)

## 舍弃项的界限

此处零行指 V 的行。若只知道 AH 的行消失，仍能收取二倍 k，却不能保证 d 的额外费用。若在整数式中把所有行都按非零计，则还会遗漏可能廉价的零行。

无原图外部点的假设参与求和。后续将有选择地保留原图边与奇表边上对 z 的两种不同限制。

## 核验范围

Lean 证明57个任意分类记录的列表求和以及全图费用消元。

在两种小图上取多组非均匀权重，对每个根逐项复算。

## 两层计数的图上核对

在两种小图上取多组非均匀权重，对每个根逐项复算。

     degree   power    total       rooted sum     largest
          3       1       75              900          99
          3       2      232             2784         330
          3       3      293             3516         405
          3       4      277             3324         391
          3       5      378             4536         492
          3       6      268             3216         374
          3       7      266             3192         378
          7       1     1375            77000        1687
          7       2     1438            80528        1780
          7       3     1435            80360        1777
          7       4     1366            76496        1708
          7       5     1489            83384        1831
          7       6     1381            77336        1723
          7       7     1451            81256        1793

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P756.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S756
    def charge (a b : Nat) (p : Bool  x  Nat) : Prop :=
      (if p.1 then a else b) <= p.2
    theorem collect (a b : Nat) (L : List (Bool  x  Nat))
        (h : forall  p  in  L, charge a b p) :
        (L.filter Prod.fst).length*a+(L.filter (fun p => !p.1)).length*b <=
        (L.map Prod.snd).sum := by
      induction L with
      | nil => simp
      | cons p L ih =>
        have c := h p (by simp)
        have e := ih (fun t r => h t (by simp [r]))
        unfold charge at c
        cases t : p.1 <;> simp [List.filter_cons,t,Nat.add_mul] at c |- <;> omega
    theorem eliminate (R k S A B : Nat) (h : S=R+56*k)
        (a : A+B <= S) : A+B <= R+56*k := by omega
    #print axioms collect
    #print axioms eliminate
    end S756

