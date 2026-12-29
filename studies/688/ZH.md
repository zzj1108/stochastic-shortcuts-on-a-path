# 全偶分支的2058张偏差表下界

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若假设的57度摩尔图上每张表的偶运输计数均为偶数，至少2058张表的数值不同于1540。本篇将参考路、覆盖秩、守恒余量和两次谱尾估计合并。原有第674篇的同分支下界为1066。

## 1　从连续估计到三个整数

反设偏差表数 b 至多2057，活动端点数为 s。由第666篇，s 至多 b。给定门槛 k，记 j 为异常度超过 k 的顶点数。为各端点预留一个度数单位，第686篇再控制四以上的部分。

    j <= s       s+kj <= 4114       (k-3)j <= 6(2057-s)

因此取三个整数上限的最小值。若 s 很小，第一项最有效。若 s 接近2057，最后一个上限迅速下降，使较低的 k 也能排除异常点集中。

## 2　将邻域成本加入

用第687篇的记号 U(s,c,k)。第一次尾界 D 控制好邻点个数至多 k 的中心数。第二次控制到异常端点与到这些中心的度数和至少为57减 k 的点。由第685篇两类点的并集至少600，故必须有

    D=U(s,0,k)        600 <= j+U(s,D,k)

这里把两个集合直接相加，只会高估并集。其间无需假定两个集合相互独立或不相交。

## 3　依端点总数选门槛

逐个 s 使用下列门槛，各段端点均计入。选择只依赖 s，不根据某个未知顶点的行为改变。

    s     0..1833     1834..1876     1877..2049     2050..2057
    k           7              8              7              6

对每个输入同时验证第二次谱估计的均值差为正、二倍 s 加二倍 D 不超过9750，以及第一节的最小上限加第二次尾界至多599。第二个条件保证第687篇的放宽合法。所需600与所得599矛盾，故 b 至少2058。

## 4　副本换算与限制

由第680篇的逐表计费，P 计诱导彼得森副本，d 和 m 分别计非零与奇数交换修正。全偶时有

    30P+2d >= 4116+m

若没有副本，所有修正都为偶且至少2058张非零。这一结论只处理全偶分支。Lean 从显式覆盖与尾界前提出发验证全部2058个 s 以及最终消元。程序独立扫描并给出切换位置的余量。

## 分段证书的最紧位置

每段列出总上界最大时的一个端点数，C 和 W 是两次尾估计。

     from    to    k      s     C     W     j   sum
        0  1833    7   1832   152   273   326   599
     1834  1876    8   1876   184   382   217   599
     1877  2049    7   2049   227   586    12   598
     2050  2057    6   2051   201   454    12   466

## 切换点附近

各列使用相同边数预算。只有一列小于600就足够。

        s       6       7       8       9
     1830     609     598     599     632
     1831     609     598     600     632
     1832     610     599     600     633
     1833     610     598     599     633
     1834     611     600     598     633
     1835     611     600     599     635
     1836     611     601     599     635
     1837     612     601     599     636
     1838     612     603     599     636
     1839     613     603     598     636
     1840     614     603     598     638
     1841     613     604     599     638
     1842     614     603     599     638
     1843     615     603     597     639
     1844     615     601     598     639
     1845     616     602     598     641
     1846     616     600     598     641
     1847     617     600     599     641
     1848     617     598     598     642

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P688.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S688
    def energy (s c : Nat) := 64*(3250*(s+3*c)-(s+c)^2)
    def gap (s c k : Nat) := 3250*(57-k)-57*(s+c)
    def upper (s c k : Nat) :=
      3250*energy s c/(energy s c+(gap s c k)^2)
    def choose (s : Nat) := if s <= 1833 then 7 else if s <= 1876 then 8
      else if s <= 2049 then 7 else 6
    def budget (s k : Nat) :=
      min s (min ((4114-s)/k) (6*(2057-s)/(k-3)))
    def valid (s : Nat) : Bool :=
      let k := choose s
      let c := upper s 0 k
      decide (6 <= k  /\  k <= 8  /\  0 < gap s c k  /\  2*s+2*c <= 9750  /\ 
        budget s k + upper s c k < 600)
    theorem scan : forall  i : Fin 2058, valid i.val = true := by decide +kernel
    theorem tail (s b k j : Nat) (bnd : b <= 2057) (lo : 6 <= k)
        (support : j <= s) (degree : s+k*j <= 2*b)
        (surplus : j*(k-3) <= 6*(b-s)) : j <= budget s k := by
      unfold budget
      have a : j <= (4114-s)/k := by
        apply (Nat.le_div_iff_mul_le (show 0 < k by omega)).mpr
        rw [Nat.mul_comm]
        omega
      have c : j <= 6*(2057-s)/(k-3) := by
        apply (Nat.le_div_iff_mul_le (show 0 < k-3 by omega)).mpr
        omega
      omega
    theorem conclusion (s b : Nat) (inc : s <= b)
        (inputs : forall  k : Nat, 6 <= k  ->  k <= 8  -> 
          let c := upper s 0 k
          0 < gap s c k  ->  2*s+2*c <= 9750  -> 
          exists  j, j <= s  /\  s+k*j <= 2*b  /\  j*(k-3) <= 6*(b-s)  /\ 
            600 <= j + upper s c k) : 2058 <= b := by
      apply Nat.le_of_not_gt
      intro bad
      have v : valid s = true := scan <s,by omega>
      unfold valid at v
      obtain <p,q,r,t,h> := of_decide_eq_true v
      obtain <j,x,y,z,m> := inputs _ p q r t
      have e := tail s b _ j (by omega) p x y z
      exact (Nat.not_lt_of_le (Nat.le_trans m (Nat.add_le_add_right e _))) h
    #print axioms scan
    #print axioms tail
    #print axioms conclusion
    end S688

