# 终点最大度反馈与二十八点覆盖

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若57度摩尔图的奇表数至多820，贪心选择最大度点至多二十八次即可覆盖全部奇表。证明使用末态对每个早期状态的反向限制。单独计算前向边数上限，在最后一步仍留下98条边的容量。

## 1　独立于选择顺序的状态

记 H 为奇表图。假设删除二十八个最大度点后仍有边。以 i 表示已删点数，记 t_i 和 L_i 为剩余边数与最大度。并列时任意选择。因为删除只会减少剩余点的度数，末态最大度 m 也是每一步的下限。

    t_0 <= 820     t_(i+1) + L_i = t_i      1 <= m=L_28 <= t_28
    L_i >= m       29m <= 820

后一个不等式也可直接将二十八次损失和末态边数相加。

## 2　有条件使用的费用

给定 t_i 的上限 u，令 g 为58减 i。定义 F 在四倍 u 小于 g 的平方时取下列整除值，否则取零。即使上限过松也不会误用第692篇。

    F(g,u) = floor((g(g-1)+g-3-2u)/(g-2))
    U_0=820    U_(i+1)=max(0,U_i-max(m,F(58-i,U_i)))

在激活区间，第692篇对实际边数给出的线性约束比代入上限后至少一样强。分母正，分子补上分母减一实现向上取整。于是每步损失至少为两个下界的较大者，归纳给出 t_i 不超过 U_i。

## 3　末端相容性

若 m 真实存在，还必须有下式。先暂时用零作统一下限，得末端容量98，故 m 至少25。依次将25、26、27、28代回，末端容量变成83、68、50、28，对应要求至少26、27、28、30。最后与 m 至多28矛盾。

    F(30,U_28) <= m <= U_28

因此算法提前停下，或删完二十八点后边集为空。所删点即为覆盖。这个结论本身尚未控制方向图的覆盖。

## 4　两种复核

Lean 对任意状态函数证明上限的传递，再逐一排除末态。程序另检验起点821时数值条件已能自洽。这只定位本判据的精度，奇表数还受偶性限制。

## 终点度逐值排除

终点度必须不超过剩余容量且不小于末次度数估计。

        m      cap      fee      failure
        1       98       25      degree
        2       98       25      degree
        3       98       25      degree
        4       98       25      degree
        5       98       25      degree
        6       98       25      degree
        7       98       25      degree
        8       98       25      degree
        9       98       25      degree
       10       98       25      degree
       11       98       25      degree
       12       98       25      degree
       13       98       25      degree
       14       98       25      degree
       15       98       25      degree
       16       98       25      degree
       17       98       25      degree
       18       98       25      degree
       19       98       25      degree
       20       98       25      degree
       21       98       25      degree
       22       98       25      degree
       23       98       25      degree
       24       95       25      degree
       25       83       26      degree
       26       68       27      degree
       27       50       28      degree
       28       28       30      degree
       29        5       31      capacity

## 带回终点信息的轨迹

各列为不同单调下限得到的边数上限。

       i   g      0     25     26     27     28     29
       0  58    820    820    820    820    820    820
       1  57    790    790    790    790    790    790
       2  56    760    760    760    760    760    760
       3  55    731    731    731    731    731    731
       4  54    702    702    702    702    702    702
       5  53    673    673    673    673    673    673
       6  52    645    645    645    645    645    644
       7  51    617    617    617    617    617    615
       8  50    590    590    590    590    589    586
       9  49    563    563    563    563    561    557
      10  48    536    536    536    536    533    528
      11  47    510    510    510    509    505    499
      12  46    484    484    484    482    477    470
      13  45    458    458    458    455    449    441
      14  44    433    433    432    428    421    412
      15  43    408    408    406    401    393    383
      16  42    383    383    380    374    365    354
      17  41    359    358    354    347    337    325
      18  40    335    333    328    320    309    296
      19  39    311    308    302    293    281    267
      20  38    287    283    276    266    253    238
      21  37    263    258    250    239    225    209
      22  36    239    233    224    212    197    180
      23  35    216    208    198    185    169    151
      24  34    193    183    172    158    141    122
      25  33    170    158    146    131    113     93
      26  32    146    133    120    104     85     64
      27  31    122    108     94     77     57     35
      28  30     98     83     68     50     28      5

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P693.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S693
    def fee (g u : Nat) :=
      if 4*u < g*g then (g*(g-1)+(g-3)-2*u)/(g-2) else 0
    def cap (m : Nat) : Nat  ->  Nat
     | 0 => 820
     | i+1 => let u := cap m i
              u - max m (fee (58-i) u)
    theorem cost (g t u L : Nat) (p : 3 <= g) (h : t <= u)
        (e : 4*t < g*g  ->  g*(g-1) <= 2*t+(g-2)*L) :
        fee g u <= L := by
      unfold fee
      split
      * apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < g-2)).mpr
        rw [Nat.succ_mul L,Nat.mul_comm L]
        have k := e (by omega)
        omega
      * omega
    def Run (t L : Nat  ->  Nat) : Prop :=
      t 0 <= 820  /\  0 < L 28  /\  L 28 <= t 28  /\ 
      (forall  i, i < 28  ->  t (i+1)+L i = t i  /\  L 28 <= L i)  /\ 
      (forall  i, i <= 28  ->  let g := 58-i
                     4*t i < g*g  ->  g*(g-1) <= 2*t i+(g-2)*L i)
    theorem track (t L : Nat  ->  Nat) (r : Run t L) (m : Nat) (b : m <= L 28)
        (i : Nat) (h : i <= 28) : t i <= cap m i := by
      induction i with
      | zero => exact r.1
      | succ i ih =>
        have u := ih (by omega)
        obtain <a,c> := r.2.2.2.1 i (by omega)
        have q := cost (58-i) _ _ _ (by omega) u (r.2.2.2.2 i (by omega))
        rw [cap]
        omega
    theorem cert : forall  m : Fin 29, cap m.val 28 < m.val  \/ 
        m.val < fee 30 (cap m.val 28) := by decide +kernel
    theorem stop (t L : Nat  ->  Nat) (r : Run t L) : False := by
      have v := r.2.2.1
      have z : L 28 < 29 := by
        apply Nat.lt_of_not_ge
        intro h
        have y := track t L r 29 (by omega) 28 (by omega)
        have e : cap 29 28 < 29 := by decide +kernel
        omega
      have a := track t L r (L 28) (by omega) 28 (by omega)
      have d := cost 30 _ _ _ (by omega) a (r.2.2.2.2 28 (by omega))
      have w : cap (L 28) 28 < L 28  \/  L 28 < fee 30 (cap (L 28) 28) :=
        cert <_,z>
      omega
    #print axioms cost
    #print axioms track
    #print axioms cert
    #print axioms stop
    end S693

