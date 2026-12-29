# 按实际次序计算被删边

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

把逐点删除的见证邻点分为起始集和先删点，得到仅按一次计入内部边的混合估计。

## V　修正与彼得森计数

在57度原图先删 S，再按顺序删去剩余度小于 k 的点。令 X 为前 x 个后删点。记 e 为 X 到 S 的边数，f 为 X 内的无向边数。每步至少有58减 k 个邻点已先行删除。

    e+f >= (58-k)x

一条内部边只会在较晚端点被删时提供见证。第690篇使用最终并集，会将这条边计两次。两种计法之差恰为 f，无需知道具体次序。

## 匹配计数的向量

取 M 为二倍原图邻接加单位阵。要使 X 对加权向量的乘积中两种边系数相同，S 上的权必须是 X 上的两倍。归一后得到

    Y=2 1_S + 1_X       <1_X,MY> = 4(e+f)+x >= (233-4k)x

单位项来自 X 自身。权比仅对这类二值非零权及等系数要求唯一。

## 核验范围

Lean 对任意逐步记录证明前缀收费，并检查移谱系数。

逐个检查样本顺序的所有前缀，将逐步计数与最终诱导边数比较。

## 小图上的次序检验

逐个检查样本顺序的所有前缀，将逐步计数与最终诱导边数比较。

      degree    seed    steps    ordered    double    surplus
           3       1        9         15        27        12
           3       3        7         15        21         6
           3       5        5         13        15         2
           3       7        3          9         9         0
           3       9        1          3         3         0
           7       1       49        175       343       168
           7      10       40        165       280       115
           7      19       31        157       217        60
           7      28       22        134       154        20
           7      37       13         80        91        11
           7      46        4         25        28         3

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P741.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S741
    def admissible (r : Nat) (L : List (Nat  x  Nat)) :=
      forall  t  in  L, r <= t.1+t.2
    theorem price (r : Nat) (L : List (Nat  x  Nat)) (h : admissible r L) :
        r*L.length <= (L.map Prod.fst).sum+(L.map Prod.snd).sum := by
      induction L with
      | nil => simp
      | cons a L ih =>
        have b := h a (by simp)
        have c := ih (fun t ht => h t (by simp [ht]))
        simp only 
        [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
        omega
    theorem weight (a b : Nat) (h : 2*a=4*b) : a=2*b := by omega
    #print axioms price
    #print axioms weight
    end S741

