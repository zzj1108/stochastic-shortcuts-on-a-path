# 方向不对称的1660门槛及两类奇性

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

方向不对称时，奇表至少1660张，奇修正至少1624张。两项下界使用的矩阵条件不同。

## III　整体费用与奇修正

按第772篇，非平凡割的较小侧大小 u 至少58。由于切割标记 g 等于 A 乘偶重向量，原图度为奇且总点数为偶，换侧不改变偶性。因此非最小情况从60开始。

    3 cut >= 168u-u(u-58)       3250 cut >= 50u(3250-u)

从60到1625，至少有一式给割不小于3320。每张奇表与每张奇修正表分别至多支付两个方向，故各至少1660。若 u 为58，第778篇给奇表至少1666，奇修正仍保留第772篇的1624。

## 为何不直接套用

第775篇用到 AHA 为零。奇修正图是 H 与逐对副本重数模二的和，一般不能直接继承双边消去。若没有副本则两图相同，两项都至少1660。

## 核验范围

Lean 逐个排除非最小割的小规模，并合并最小割分支。

比较两个割下界并按十进区间提取最小值。

## 割侧范围的极小费用

比较两个割下界并按十进区间提取最小值。

      from    to     argmin    cut     half
        60    61         60     3320     1660
        62    63         62     3390     1695
        64    65         64     3456     1728
        66    67         66     3520     1760
        68    69         68     3582     1791
        70    79         70     3640     1820
        80    99         80     3902     1951
       100   199        100     4847     2424
       200   399        200     9385     4693
       400   799        400    17539     8770
       800  1625        800    30154    15077

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P779.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S779
    theorem grid : forall  i : Fin 1566, let s := i.val+60
        3*3320+s*(s-58) <= 168*s  \/  3250*3320 <= 50*s*(3250-s) := by decide 
        +kernel
    theorem large (s cut : Nat) (a : 60 <= s) (b : s <= 1625)
        (p : 168*s <= 3*cut+s*(s-58)) (q : 50*s*(3250-s) <= 3250*cut) :
        3320 <= cut := by
      have h := grid <s-60,by omega>
      dsimp only at h
      rw [show s-60+60=s by omega] at h
      omega
    theorem join (s B m c : Nat) (lo : 58 <= s) (p : s%2=0)
        (u : 3248 <= c) (a : c <= 2*B) (b : c <= 2*m)
        (x : s=58  ->  1666 <= B) (y : 60 <= s  ->  3320 <= c) :
        1660 <= B  /\  1624 <= m := by omega
    #print axioms grid
    #print axioms large
    #print axioms join
    end S779

