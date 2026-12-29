# 跨越四个覆盖规模的方向图消失判据

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若存在至多29点的极小覆盖且奇表至多870，覆盖外的方向图必空。在二十六点与二十七点之间需要切换估计。

## II　奇表的自适应覆盖

固定奇表图的极小覆盖 W。若方向矩阵 D 对称且外部诱导图非空，取其最小正度 d，记总度为 R，令 g 为58减 w。第694篇中根与二层树外的行组互不相交，得到下界。第718篇按核字分配给出上界。

    R >= (g-1)(g-d) + (1+d^2)d
    R <= B        2R <= (g+2)(B-wg)

当 w 至多26时，d 至多25，第一式在 g 等于32时已超过870。更小的覆盖只会增大代价。对于27至29，第一式本身不够，代入第二个上限之后仍然矛盾。

## 公式的适用边界

该比较只消去覆盖外部的方向边。若欲用同一方法再扩大覆盖，必须另行扩大第665篇的共同覆盖刚性区间。下一部分将专门处理方向全零时的长覆盖。

## 核验范围

Lean 证明极小度全扫描与覆盖余量的组合。

第一列为覆盖大小，末列是外部非空时奇表数的必要下限，内部方向尚未处理。

## 两种费用在哪些位置相交

第一列为覆盖大小，末列是外部非空时奇表数的必要下限，内部方向尚未处理。

      w   g    best d   demand   required B
     18  40         4     1472         1472
     19  39         3     1398         1398
     20  38         3     1325         1325
     21  37         3     1254         1254
     22  36         3     1185         1185
     23  35         3     1118         1118
     24  34         3     1053         1053
     25  33         3      990          990
     26  32         3      929          929
     27  31         3      870          890
     28  30         3      813          891
     29  29         3      758          890
     30  28         3      705          887
     31  27         3      654          883
     32  26         3      605          876
     33  25         3      558          867
     34  24         3      513          856
     35  23         3      470          843

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P719.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S719
    def need (g d : Nat) := (g-1)*(g-d)+(1+d^2)*d
    theorem grid : forall  w d : Fin 30, 0 < d.val  ->  d.val < w.val  -> 
        let g := 58-w.val
        870 < need g d.val  \/  (g+2)*(870-w.val*g) < 2*need g d.val := by
      decide +kernel
    theorem vanish (w d R B : Nat) (size : w <= 29)
        (pos : 0 < d) (hi : d < w) (b : B <= 870)
        (cost : need (58-w) d <= R) (h : R <= B)
        (cap : 2*R <= (58-w+2)*(B-w*(58-w))) : False := by
      have x := grid <w,by omega> <d,by omega> pos hi
      dsimp only at x
      have a := Nat.mul_le_mul_left (58-w+2)
        (show B-w*(58-w) <= 870-w*(58-w) by omega)
      omega
    #print axioms grid
    #print axioms vanish
    end S719

