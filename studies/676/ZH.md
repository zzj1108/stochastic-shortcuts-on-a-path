# 最大度删除的二十层整数证书

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若奇表图至多720条边，连续删除最大度顶点后有两种结局。或者十九步以内已覆盖全部边，或者余图至多256条边且最大度至少25。我们给出逐层可核的证书，允许每步选取不同的最大度点。

## 1　为何删除次序可以自适应

按第675篇，在原图上删去任意 w 点后，剩余奇表图满足距离参数 g 等于58减 w 的二元限制。每次删点都重新从原始邻接矩阵取行列，不需要先前步骤保留的核字继续存在。删除的孤点不计入操作数。

设当前边数至多 t，预期最大度下界为 k。若最大度小于 k，在短支撑下取 l 为最大度；在长支撑下取 d 为最小正度，l 为这一点的最轻邻点度。两种失败证据分别如下。

    0 <= l < k       2l >= g       l(g-l) <= t
    1 <= d <= l < k      d(ceil(3g/2)-d+l) <= 2t      (g-d)(g-l)+l <= 2t

所有待测 k 均小于 g，因而正部不会引起歧义。逐行否定这两种有限存在命题，就能在实际边数未知时确认至少删掉 k 条边。

## 2　逐层递推

从 t 为720出发。非空时删去最大度顶点，下一层上限取 t 减 k。前十九个下界依次如下，最后十二项均为24。

    26 26 25 25 25 24 25 24 24 24 24 24 24 24 24 24 24 24 24

例如第一步短支撑至少40，长支撑至少26，故取26。第六步先允许最大度24，第七步又保证25。这不表示真实最大度可以上升，只反映两个单独下界强弱不同。

## 3　尾层的约束

若十九步后仍非空，则各步确实执行，累计删去至少464条边，故此时 t 至多256。再以 g 为39测试，得到最大度至少25。这一界适用于所有此前选择，并将反过来限制早期各步。

本篇保留十九步后非空的假设，避免直接把最后一次试算当成实际删除。只有在证明尾层不可能后，才可将所选顶点看作覆盖。

## 4　核验

Lean 由有限否定式证明两种支撑下的度数下界，分别对二十组参数作内核归约，并检查累计损失。程序以相反方向寻找各层仍被数值条件允许的最小候选，附表同时列出两类成本。

## 逐层最大度证书

短支撑和长支撑分别求界。第19行只用到删除前的下界。

      w    g    cap  short   long     d  floor   next
      0   58    720     40     26    14     26    694
      1   57    694     40     26    14     26    668
      2   56    668     39     25    14     25    643
      3   55    643     39     25    13     25    618
      4   54    618     38     25    13     25    593
      5   53    593     37     24    13     24    569
      6   52    569     37     25    11     25    544
      7   51    544     36     24    12     24    520
      8   50    520     36     24    11     24    496
      9   49    496     35     24    11     24    472
     10   48    472     35     24    10     24    448
     11   47    448     34     24    10     24    424
     12   46    424     34     24     9     24    400
     13   45    400     33     24     9     24    376
     14   44    376     33     24     8     24    352
     15   43    352     32     24     8     24    328
     16   42    328     32     24     7     24    304
     17   41    304     32     24     7     24    280
     18   40    280     31     24     7     24    256
     19   39    256     31     25     5     25    231

## 长支撑的极小候选

给出允许最小邻点度的数值见证，仅满足两条标量约束。

      w    d    l     mass   product    2cap
      0   14   26     1386      1434    1440
      1   14   26     1372      1359    1388
      2   14   25     1330      1327    1336
      3   13   25     1235      1285    1286
      4   13   25     1209      1214    1236
      5   13   24     1183      1184    1186
      6   11   25     1012      1132    1138
      7   12   24     1068      1077    1088
      8   11   24      968      1038    1040
      9   11   24      957       974     992
     10   10   24      860       936     944
     11   10   24      850       875     896
     12    9   24      756       838     848
     13    9   24      747       780     800
     14    8   24      656       744     752
     15    8   24      648       689     704
     16    7   24      560       654     656
     17    7   24      553       602     608
     18    7   24      539       552     560
     19    5   25      395       501     512

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P676.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S676
    def row (g t k : Nat) : Bool := decide (forall  i : Fin k,
      let l := i.val
      (2*l < g  \/  t < l*(g-l))  /\ 
      forall  j : Fin k, let d := j.val+1
        l < d  \/  2*t < d*((3*g+1)/2-d+l)  \/  2*t < (g-d)*(g-l)+l)
    theorem floorShort (g t k L : Nat) (h : row g t k = true)
        (a : g <= 2*L) (b : L*(g-L) <= t) : k <= L := by
      apply Nat.le_of_not_gt
      intro u
      unfold row at h
      have w := (of_decide_eq_true h <L,u>).1
      change 2*L < g  \/  t < L*(g-L) at w
      omega
    theorem floorLong (g t k d l L : Nat) (h : row g t k = true)
        (a : 0 < d) (b : d <= l) (c : l <= L)
        (e : d*((3*g+1)/2-d+l) <= 2*t)
        (f : (g-d)*(g-l)+l <= 2*t) : k <= L := by
      apply Nat.le_of_not_gt
      intro u
      unfold row at h
      have w := (of_decide_eq_true h <l,by omega>).2 <d-1,by omega>
      change l < d-1+1  \/  2*t < (d-1+1)*((3*g+1)/2-(d-1+1)+l)  \/ 
        2*t < (g-(d-1+1))*(g-l)+l at w
      rw [Nat.sub_add_cancel a] at w
      omega
    theorem step0 : row 58 720 26 = true := by decide +kernel
    theorem step1 : row 57 694 26 = true := by decide +kernel
    theorem step2 : row 56 668 25 = true := by decide +kernel
    theorem step3 : row 55 643 25 = true := by decide +kernel
    theorem step4 : row 54 618 25 = true := by decide +kernel
    theorem step5 : row 53 593 24 = true := by decide +kernel
    theorem step6 : row 52 569 25 = true := by decide +kernel
    theorem step7 : row 51 544 24 = true := by decide +kernel
    theorem step8 : row 50 520 24 = true := by decide +kernel
    theorem step9 : row 49 496 24 = true := by decide +kernel
    theorem step10 : row 48 472 24 = true := by decide +kernel
    theorem step11 : row 47 448 24 = true := by decide +kernel
    theorem step12 : row 46 424 24 = true := by decide +kernel
    theorem step13 : row 45 400 24 = true := by decide +kernel
    theorem step14 : row 44 376 24 = true := by decide +kernel
    theorem step15 : row 43 352 24 = true := by decide +kernel
    theorem step16 : row 42 328 24 = true := by decide +kernel
    theorem step17 : row 41 304 24 = true := by decide +kernel
    theorem step18 : row 40 280 24 = true := by decide +kernel
    theorem step19 : row 39 256 25 = true := by decide +kernel
    theorem budget (t u a : Nat) (h : t <= 720) (s : 464 <= a)
        (r : u+a = t) : u <= 256 := by omega
    theorem losses : 
        (26+26+25+25+25+24+25+24+24+24+24+24+24+24+24+24+24+24+24:Nat)=464 := by 
        decide
    #print axioms floorShort
    #print axioms floorLong
    #print axioms step0
    #print axioms step1
    #print axioms step2
    #print axioms step3
    #print axioms step4
    #print axioms step5
    #print axioms step6
    #print axioms step7
    #print axioms step8
    #print axioms step9
    #print axioms step10
    #print axioms step11
    #print axioms step12
    #print axioms step13
    #print axioms step14
    #print axioms step15
    #print axioms step16
    #print axioms step17
    #print axioms step18
    #print axioms step19
    #print axioms budget
    #print axioms losses
    end S676

