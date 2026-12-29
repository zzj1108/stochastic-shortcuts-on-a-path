# 正奇表数的1208界

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在假设的57度直径二摩尔图中，若至少一条非边的偶运输数为奇，则这种非边至少有1208条。

## II　两张图的共同覆盖

反设奇表数 B 在一至1206之间。令 H 为奇表图，D 为邻接乘 H 在原图边上的二元限制。由第660、720篇的非零割费用，D 不对称要求至少1425张奇表，故此处对称。

取 W 为方向度至少十二或奇表度超过方向度加54的点。第751至760篇产生根费用及零行的两种约束。第761、762篇证明 W 同时覆盖 H 与 D。第766至768篇以两笔预算推出

    |W| <= 24

实际上第769篇再降到22。只需24就足以完成证明。

## 从小覆盖读回

由第663篇在 W 外的独占邻点恢复有向方阵。第664篇证明若一行指向非邻点，则至少58减 w 个独占邻点分别需要不同的伙伴，而至多有 w 减二个。于是只剩原图边。第665篇再用双边消去读回方向矩阵为零及 H 为空，与假设矛盾。

第651篇给 B 偶，因此下一候选为1208。这个数只约束正支撑，不能将零支撑一并排除。

## 核验范围

Lean 将两个覆盖预算合成反证并使用总数偶性。共同覆盖的恢复定理由第663至665篇提供。

逐个检查从872至1206的偶数与全部可能的共同覆盖大小，按区间报告存活数。

## 先前允许的奇表数

逐个检查从872至1206的偶数与全部可能的共同覆盖大小，按区间报告存活数。

      first    last    sizes tried   pairs left
        872     894          1414            0
        896     918          1462            0
        920     942          1510            0
        944     966          1558            0
        968     990          1606            0
        992    1014          1654            0
       1016    1038          1702            0
       1040    1062          1750            0
       1064    1086          1798            0
       1088    1110          1846            0
       1112    1134          1894            0
       1136    1158          1942            0
       1160    1182          1990            0
       1184    1206          2038            0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P770.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S770
    structure Record (B : Nat) where
      w : Nat
      K : Nat
      rigidity : 30 <= w
      small : 12*w <= K
      degree : K <= 2*B
      pairs : 2*K <= 2*B+w*(w-1)
      primary : 792*w <= 11*K+5*(w*(w-1))
      mixed : 432*w <= 24*B+w*(w-1)
    theorem grid : forall  i : Fin 202, 30 <= i.val  -> 
        let w := i.val
        let M := w*(w-1)
        26532+21*M < 1584*w  \/  26532+5*M < 792*w  \/  28944+M < 432*w := by 
        decide +kernel
    theorem floor (B : Nat) (p : 0 < B) (e : B%2=0)
        (data : 0 < B  ->  B <= 1206  ->  Record B) : 1208 <= B := by
      by_cases q : B <= 1206
      * obtain <w,K,r,s,d,t,a,b> := data p q
        have h := grid <w,by omega> r
        dsimp only at h
        omega
      * omega
    #print axioms grid
    #print axioms floor
    end S770

