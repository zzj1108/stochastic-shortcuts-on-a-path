# 全部剩余图的最大颜色数

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

允许不同外点时，最优表示的最大颜色数等于剩余图可分解的最多简单圈数。对16807种图作无同构约化的穷举。

## I　单个彼得森副本的三元组表示

由第807篇，每个非空颜色类为偶度图。从任意非孤立点出发沿未用边走，首次重复顶点时截下一条简单圈。删去后各度仍偶，归纳分解到空集。因此颜色数不超过某个圈分解的圈数。

反过来给各圈不同的通用外点即可。第804篇提供2700个，任何分解按边数至多需要五个。第808篇进一步排除五。因此求最大颜色数可以完全脱离未知宿主的其余边。

## 穷举的完备性

令 C(R) 为最大值，空图取零。任一分解中首边属于唯一简单圈，所以

    C(R)=1+max { C(R minus L) : L a cycle containing first edge }

程序保存每种长度组合而非只保留最大值，因而能检查是否漏掉短圈分支。十边图中有132种最多只能用一个外点，十二边图中恰十种能用四个。

## 核验范围

Lean 验证圈长度的加总界。完整分布由 Python 的递归穷举给出。

固定首边，列出经过它的每条简单圈，递归处理删去该圈后的边集。缓存键为排序后的剩余边。

## 逐边数的最大颜色分布

固定首边，列出经过它的每条简单圈，递归处理删去该圈后的边集。缓存键为排序后的剩余边。

     edges     max colors     graphs
        10              1        132
        10              2         96
        10              3         15
        11              2       1320
        11              3        300
        12              2       2100
        12              3       2210
        12              4         10
        13              3       5640
        13              4        120
        14              3       3375
        14              4        465
        15              3        444
        15              4        580

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P809.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S809
    theorem lengths (L : List Nat) (p : forall  i  in  L, 3 <= i) :
        3*L.length <= L.sum := by
      induction L with
      | nil => decide
      | cons a l ih =>
        have x := p a (by simp)
        have y := ih (fun i h => p i (by simp [h]))
        simp only [List.length_cons,List.sum_cons]
        omega
    theorem equal (n e : Nat) (h : 3*n <= e) (p : 4 <= n) (q : e <= 12) :
        n=4  /\  e=12 := by omega
    #print axioms lengths
    #print axioms equal
    end S809

