# 奇表图与方向图的共用顶点覆盖

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

假设奇表正数不超过462。我们证明其中所有度至少30的顶点至多28个，且它们同时覆盖奇表和由局部奇性导出的原图边。共同覆盖把一个矩形的双边消去问题变成小方阵的恢复问题。

## 1　覆盖的大小

沿用第661篇的 H、A、B。原图参数为 (3250,57,0,1)。H 的非零度数都是偶数。由第651篇，若 H 非零，其活动集大小 s 至少58，因为缩短邻接核中有非零字。

两端度数至多28时，第661篇的代价最少为30的平方加28，即928，大于两倍 B。故令 W 为度至少30的点集即可覆盖 H。设大小 w。除 W 之外每个活动点至少重二，故

    30w + 2(s-w) <= 2B <= 924       w <= 28

## 2　原图方向边

在原图边 ij 上令 D(ij) 等于 AH 的相应项，其余为零。这就是第655篇的方向矩阵，因为真实副本在每个邻域贡献偶度。第660篇第二节的割证明也能直接按 B 计费。每个 H 位置对应一条无向非边，在原图割上至多翻转两条边。非零割至少需要1425张奇表，所以 D 对称。

写 L 为 W 的补集。考虑 D 在 L 上的诱导图 J，边数 h。每条 J 边 ij 的方向 ij 需要 H 中一条以 j 为端点、中心为 i 的非边。另一端必须属于 W。反向也要一条。每条跨越覆盖的 H 边唯一决定它的外端点与中心，不能重复收费。

    2h <= edges_H(W,L) <= min(B,924-30w)

## 3　删行后仍能使用乘积界

取 Z 为既不属于 W 又不邻接 W 的点。第655篇有下式，令 F 为 I 加 A。左侧在 Z 乘 Z 上为零，因为 H 没有 L 内部的边，Z 的原图邻点也全在 L。

    H + AH + HA = F D F

J 的每个非孤立点都邻接 W。确实一个方向至少需要一个 W 中的端点。因此在 Z 行、J 的活动列上可将 F 换成 A，记截得的矩阵为 T，得到 TJ 乘 T 转置为零，孤立坐标省去。

每个活动列 i 对每个 W 点至多损失一次。若邻接便损失该点本身，否则至多损失唯一中心，故列重至少57减 w。对 i 的每个 J 邻点 j，反向标记要求 j 有一名 W 邻点，它不邻接 i。不同 j 不能选择同一名，否则出现四圈。故 J 度至多 w 减一。

## 4　最小度的两面限制

若 h 正，取最小正度 d 的点及其一个度为 l 的邻点。第661篇给出下式，第二项利用 l 不超过 w 减一且表达式随 l 递减。

    2h >= (58-w-d)(59-2w) + w-1

另一方面，J 是围长至少五的图。以最小度点作根看两层，活动点至少一加 d 平方。故

    2h >= d(1+d^2)

当 w 至多19时，在第一式代入 d 至多 w 减一，所得下界严格超过第二节上限。特别是 w 为19时，下界459超过354。若 w 至少20且 d 至少七，则第二式至少350，而上限至多324。余下 d 从一到六由附录有限核验。

## 5　核验与结论

全部区间均矛盾，因此 W 同时覆盖两个图。这个结论仍是对小规模假设的必要条件。Lean 检查计费、低度区间及大度下界，程序按真实度范围独立最小化两种代价。矩阵截取和关联的唯一性由正文证明。

## 方向边的两种代价

对每个覆盖大小选使必要预算最低的最小度。

       w    cap   need    d    prod    gap
       2    462   3026     1    3026   2564
       3    462   2811     2    2811   2349
       4    462   2604     3    2604   2142
       5    462   2405     4    2405   1943
       6    462   2214     5    2214   1752
       7    462   2031     6    2031   1569
       8    462   1856     7    1856   1394
       9    462   1689     8    1689   1227
      10    462   1530     9    1530   1068
      11    462   1379    10    1379    917
      12    462   1271    10    1271    809
      13    462   1167    10    1167    705
      14    462   1067    10    1067    605
      15    462   1000     9    1000    538
      16    444    906     9     906    462
      17    414    816     9     816    402
      18    384    738     9     730    354
      19    354    669     8     669    315
      20    324    589     8     589    265
      21    294    520     8     513    226
      22    264    456     7     456    192
      23    234    386     7     386    152
      24    204    331     6     331    127
      25    174    267     6     267     93
      26    144    214     5     214     70
      27    114    156     5     156     42
      28     84    105     4     105     21

## 轻端点的强制伙伴

末列若超过924便不能同28度点配对。

       k     min     cost28
       2      44       1708
       4      42       1648
       6      42       1588
       8      42       1528
      10      40       1468
      12      40       1408
      14      38       1348
      16      38       1288
      18      36       1228
      20      36       1168
      22      34       1108
      24      32       1048
      26      32        988
      28      30        928

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P662.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S662
    def sqCost (w d : Nat) := (58-w-d)*(59-2*w)+(w-1)
    def excess (w : Nat) := 924-30*w
    def test (w d : Nat) :=
      decide (excess w < sqCost w d  \/  excess w < d*(1+d*d))
    theorem rangeCheck : forall  i : Fin 28, forall  j : Fin 6,
        test (i.val+1) (j.val+1) = true := by decide +kernel
    theorem highMin (d : Nat) (h : d >= 7) :
        350 <= d*(1+d*d) := by
      have a := Nat.mul_le_mul h h
      exact Nat.mul_le_mul h (Nat.add_le_add_left a 1)
    theorem bigBudget : forall  i : Fin 19, min 462 (excess (i.val+1)) <
        sqCost (i.val+1) i.val := by decide +kernel
    theorem lowCover (k l b : Nat) (x : k <= 28) (y : l <= 28)
        (bound : b <= 462) (test1 : (58-k)*(58-l)+l <= 2*b) : False := by
      have a := Nat.mul_le_mul_right (58-l) (show 30 <= 58-k by omega)
      omega
    theorem sizeCover (w b s : Nat) (a : 30*w+s <= 2*b)
        (j : 116 <= 2*w+s) (h : b <= 462) : w <= 28 := by omega
    theorem angles (h b w s : Nat) (a : 2*h <= s)
        (j : 30*w+s <= 2*b) (c : b <= 462) : 2*h <= 924-30*w := by omega
    theorem packing (d z q : Nat) (x : 1+d*d <= z)
        (y : d*z <= q) : d*(1+d*d) <= q := Nat.le_trans (Nat.mul_le_mul_left d x) y
    #print axioms rangeCheck
    #print axioms highMin
    #print axioms bigBudget
    #print axioms lowCover
    #print axioms sizeCover
    #print axioms angles
    #print axioms packing
    end S662

