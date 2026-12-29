# 两个计价函数与最小公共斜率

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

将投影需求与高和覆盖联合计价，可用斜率59的两个线性函数控制全部局部项。对未选点的指定截距，整数斜率58不够。

## III　零方向支撑与列重

在零方向假设下，取第722篇给出的58点 S，故其上 k 加 q 至少58。定义局部净供给为第724篇的供给减去需求，总和非负。

    f = kq-k(58-k)_+
    f <= 59(k+q-58)               on S
    f <= 59(k-2)+2q-112           outside S in U

当 k 至多58，第一式只要将非负差的系数 k 放宽。k 更大时，把 kq 拆成58q与剩余项，使用 q 至多57。第二式在二至56之间使用需求至少112，余下每份度数至多供给57。

当 k 至少58，第二式只需二倍 k 减二的差至少112。代入 k 为58、q 为57时，斜率降至58将少56。这个反例仅针对局部放松，不证明真实图能取到这些数。

## 核验范围

Lean 证明适用于无上界偶度的两式，单独处理高于58的尾部。

每个偶度穷举内部度零至57。最后一列为未选点改用58后的最小余量。

## 斜率证书的最小余量

每个偶度穷举内部度零至57。最后一列为未选点改用58后的最小余量。

      k    selected    other   other at 58
      2           0        0             0
      4           0      108           106
      6           0      208           204
      8           0      300           294
     10           0      384           376
     12           0      460           450
     14           0      528           516
     16           0      588           574
     18           0      640           624
     20           0      684           666
     22           0      720           700
     24           0      748           726
     26           0      768           744
     28           0      780           754
     30           0      784           756
     32           0      780           750
     34           0      768           736
     36           0      748           714
     38           0      720           684
     40           0      684           646
     42           0      640           600
     44           0      588           546
     46           0      528           484
     48           0      460           414
     50           0      384           336
     52           0      300           250
     54           0      208           156
     56           0      108            54
     58           0        0           -56
     60          61        4           -54
     62          65        8           -52
     64          69       12           -50
     66          73       16           -48

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P725.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S725
    theorem selected (k q : Nat) (b : q <= 57) (s : 58 <= k+q) :
        k*q+59*58 <= k*(58-k)+59*(k+q) := by
      by_cases h : k <= 58
      * have a := Nat.mul_le_mul_right (k+q-58) (show k <= 59 by omega)
        have z := Nat.mul_le_mul_left k s
        rw [Nat.mul_sub,Nat.mul_add] at a
        rw [Nat.mul_add] at z
        rw [Nat.mul_sub]; omega
      * have a := Nat.mul_le_mul_right (k-58) b
        have e := Nat.mul_le_mul_right q (show 58 <= k by omega)
        rw [Nat.mul_sub,Nat.mul_comm q] at a
        omega
    theorem other (k q : Nat) (l : 2 <= k) (p : k%2=0) (b : q <= 57) :
        k*q+112 <= k*(58-k)+59*(k-2)+2*q := by
      have a := Nat.mul_le_mul_right (k-2) b
      have e := Nat.mul_le_mul_right q l
      rw [Nat.mul_sub, Nat.mul_comm q k] at a
      by_cases h : 58 <= k
      * omega
      have c : forall  i : Fin 57, 2 <= i.val  -> 
          112 <= i.val*(58-i.val) := by decide +kernel
      have w : 112 <= k*(58-k) := c <k,by omega> l
      omega
    #print axioms selected
    #print axioms other
    end S725

