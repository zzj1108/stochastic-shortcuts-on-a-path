# 一次确定的最小覆盖和匹配

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

严格稀疏时，重顶点集是唯一最小覆盖，最大匹配数等于其大小，即使重顶点之间仍有边。

## I　矩形消去与小覆盖

第704篇中 W 覆盖全部 t 条边，且每个成员至少有 g 减 w 个覆盖外邻点，严格多于 w。若另一覆盖漏掉某成员，必须包含其全部外邻点，即使允许用内部边的两端同时收费也无济于事。

## 匹配的直接构造

将重顶点任意排成序列。逐个在 L 中选尚未使用的邻点。第 i 步之前仅有 i 减一个标号失效。最后一步至少还剩 g 减二倍 w 加一项。

    number of saturating matchings >= (g-w)! / (g-2w)!

固定顺序后，两条选择序列不同就给出不同匹配，因为重侧端点已固定。任何匹配至多使用 w 条边，恰有 w 条时不能使用内部边，否则至少消耗 w 加一个重端点。

即使任意删去 g 减二倍 w 个轻点，逐点构造仍能完成。若删得更多，完全二部取等模型已能使可选点不足。这给出了恰当的鲁棒性边界。

## 核验范围

Lean 通过列表递归构造不同代表，并核验较小覆盖不能漏掉一行。

对不同覆盖大小逐个计算任意贪心顺序下最坏一步的剩余选择及匹配计数。

## 逐行代表的可选数

对不同覆盖大小逐个计算任意贪心顺序下最坏一步的剩余选择及匹配计数。

      w   last choices      log10 lower count
      1             57                1.75587
      2             55                3.48855
      3             53                5.19703
      4             51                6.88024
      5             49                8.53702
      6             47               10.16608
      7             45               11.76605
      8             43               13.33540
      9             41               14.87246
     10             39               16.37539
     11             37               17.84213
     12             35               19.27041
     13             33               20.65764
     14             31               22.00094
     15             29               23.29701
     16             27               24.54206
     17             25               25.73172
     18             23               26.86088
     19             21               27.92346
     20             19               28.91218
     21             17               29.81812
     22             15               30.63013
     23             13               31.33390
     24             11               31.91040
     25              9               32.33317
     26              7               32.56284
     27              5               32.53481
     28              3               32.12263

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P705.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S705
    theorem chooseDistinct (n : Nat) (sets : Nat  ->  Nat  ->  Prop)
        (supply : forall  i, i < n  ->  forall  used : List Nat, used.length <= i  
        -> 
          exists  x, sets i x  /\  x \u2209 used) :
        exists  a : List Nat, a.Nodup  /\  a.length=n  /\ 
          (forall  i, i < n  ->  exists  x, a[n-1-i]? = some x  /\  sets i x) := by
      induction n with
      | zero => exact <[], by simp>
      | succ n ih =>
        obtain <u,p,q,r> := ih (fun i h => supply i (by omega))
        obtain <x,v,k> := supply n (by omega) u (by omega)
        refine <x::u,List.nodup_cons.mpr <k,p>, by simp [q], ?_>
        intro i h
        by_cases b : i=n
        * subst i; exact <x,by simp,v>
        obtain <y,s,t> := r i (by omega)
        refine <y,?_,t>
        rw [show n+1-1-i=(n-1-i)+1 by omega, List.getElem?_cons_succ]
        exact s
    theorem omission (g w v : Nat) (a : 2*w < g) (p : g-w <= v) :
        w < v := by omega
    #print axioms chooseDistinct
    #print axioms omission
    end S705

