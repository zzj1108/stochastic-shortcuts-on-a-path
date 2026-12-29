# 由边界秩读出度数分布的四个尾部

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

全偶时每个可排除的删除前缀均给一个异常度尾部下界。不同门槛共享端点集，所得四个下界可以相加。

## V　副本关联与零副本障碍

令 r(v) 为偏离1540的表在 v 的度，s 为正度点数，j(k) 计 r 至少 k 的点。记 X 为第792篇排除的前缀长。假设 s 至多1135，X 至多180，门槛 k 至少13。

依第793篇，停止时的余图 E 连通。第672篇使 Q 减去实际比值倍的 G 在 E 内为零。按 E 的补集和 E 分块，前 s 加 x 行至多贡献同样多的秩，其中 x 小于 X 为实际追加删除数。其余行仅在非零边界行对应的列上有支撑。

## 不同伙伴的来源

若边界行 v 与 E 中 w 的项非零，对 w 的每个内部邻点 z 用交换式。唯一共同邻点性质迫使在 z 的其余邻点中有一个与 v 形成异常非边，且不同 z 对应不同伙伴。因此这种边界行至多 j(k) 行。第788篇给

    1231 <= rank <= s+x+j(k)       s+j(k) >= max(s,1232-X)

相加只是在计算每点跨过多少个门槛。一个点可以在四次中全部出现，不能把尾部解释成互不相交的点集。

## 核验范围

Lean 从秩区间和前缀长度推出四项的下界。矩阵边界解释在正文。

取第792篇在1080处的四个失败步数，列出各端点规模需要的尾部点数及总费用。

## 固定剥离上限时的四项

取第792篇在1080处的四个失败步数，列出各端点规模需要的尾部点数及总费用。

         s      j13     j16     j19     j22     total
      1020     151     134     107      60      4532
      1025     146     129     102      55      4532
      1030     141     124      97      50      4532
      1035     136     119      92      45      4532
      1040     131     114      87      40      4532
      1045     126     109      82      35      4532
      1050     121     104      77      30      4532
      1055     116      99      72      25      4532
      1060     111      94      67      20      4532
      1065     106      89      62      15      4532
      1070     101      84      57      10      4532
      1075      96      79      52       5      4532
      1080      91      74      47       0      4532

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P794.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S794
    theorem tailBound (s j x h R X : Nat) (a : x < X) (b : h <= j)
        (c : 1231 <= R) (d : R <= s+x+h) :
        max s (1232-X) <= s+j := by omega
    theorem combine (s l a b c d i j k u : Nat) (p : l <= s)
        (A : max s (1232-a) <= s+i) (B : max s (1232-b) <= s+j)
        (C : max s (1232-c) <= s+k) (D : max s (1232-d) <= s+u) :
        max l (1232-a)+max l (1232-b)+max l (1232-c)+max l (1232-d)
          <= 4*s+i+j+k+u := by
      have q (x : Nat) : max l x <= max s x := Nat.max_le.mpr
        <Nat.le_trans p (Nat.le_max_left s x),Nat.le_max_right s x>
      exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (q _) (q _)) (q _)) (q _))
          (Nat.le_trans (Nat.add_le_add (Nat.add_le_add
            (Nat.add_le_add A B) C) D) (by omega))
    #print axioms tailBound
    #print axioms combine
    end S794

