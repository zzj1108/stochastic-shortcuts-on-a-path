# 小于四分之一平方的覆盖定理

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若四倍边数小于距离参数的平方，则高于半距的顶点不足半距。它们覆盖所有边，且覆盖的每个成员在外部至少有 g 减 w 个邻点。

## I　矩形消去与小覆盖

沿用第701篇二元矩形消去式，令 W 为全部度超过 g 一半的点，w 为其大小，t 为边数。第701至703篇说明 W 是覆盖，且每个成员的交叉度至少 g 减 w。若没有边则取空覆盖。

假设 w 至少半距。重侧度数和至少 wg 除以二。轻侧度数和等于全部交叉边数，不小于 w 乘 g 减 w 的积。

    4t >= 3wg-2w^2 = g^2 + (2w-g)(g-w)

由 w 小于 g，末项非负，矛盾。对较小一侧直接按交叉边收费给出

    2w < g       t >= w(g-w)

## 取整与锐性

右端随 w 严格增加直至半距。反解二次式取小根并向下取整，就能从边数上限直接得到覆盖。取完全图的边点关联矩阵 T，J 取两部大小分别为 w 和 g 减 w 的完全二部图。

J 是全一列与一侧指示列的两种外积之和。T 消去全一列，故满足矩形消去并在乘积式取等。这说明进一步改进必须加入原图信息。

## 核验范围

Lean 证明带交叉预算的半距排除和乘积结论。

以58为距离，分列高点与低点两侧的度数预算。

## 稀疏区间内的最小预算

以58为距离，分列高点与低点两侧的度数预算。

     w     heavy      light     min t    strict
     1        57         57        57         1
     2       112        112       112         1
     3       165        165       165         1
     4       216        216       216         1
     5       265        265       265         1
     6       312        312       312         1
     7       357        357       357         1
     8       400        400       400         1
     9       441        441       441         1
    10       480        480       480         1
    11       517        517       517         1
    12       552        552       552         1
    13       585        585       585         1
    14       616        616       616         1
    15       645        645       645         1
    16       672        672       672         1
    17       697        697       697         1
    18       720        720       720         1
    19       741        741       741         1
    20       760        760       760         1
    21       777        777       777         1
    22       792        792       792         1
    23       805        805       805         1
    24       816        816       816         1
    25       825        825       825         1
    26       832        832       832         1
    27       837        837       837         1
    28       840        840       840         1
    29       870        841       856         0
    30       900        840       870         0
    31       930        837       884         0
    32       960        832       896         0
    55      1650        165       908         0
    56      1680        112       896         0
    57      1710         57       884         0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P704.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S704
    theorem half (g w t : Nat) (s : w <= g) (p : 4*t < g*g)
        (h : w*g+2*(w*(g-w)) <= 4*t) : 2*w < g := by
      apply Nat.lt_of_not_ge
      intro a
      have x := Nat.mul_le_mul_right (g-w) a
      rw [Nat.mul_assoc] at x
      have y : g*(g-w)+g*w=g*g := by rw [<- Nat.mul_add]; congr 1; omega
      rw [Nat.mul_comm g w] at y
      omega
    theorem strict (g w v : Nat) (a : w < v) (b : 2*v <= g) :
        w*(g-w) < v*(g-v) := by
      have p := Nat.mul_lt_mul_of_pos_left (show w < g-v by omega)
        (show 0 < v-w by omega)
      have e := congrArg (fun x : Nat => x*(g-v)) (show v=w+(v-w) by omega)
      have h := congrArg (fun x : Nat => w*x) (show g-w=(g-v)+(v-w) by omega)
      simp only [Nat.add_mul, Nat.mul_add] at e h
      rw [Nat.mul_comm (v-w) w] at p
      omega
    #print axioms half
    #print axioms strict
    end S704

