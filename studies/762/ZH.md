# 排除共同覆盖之外的方向边

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

第761篇的顶点集也覆盖方向图。这里按两端零行数排序，奇表度的次序无须相同。

## II　两张图的共同覆盖

假设 R 至多2412，D 对称。若 xy 为覆盖外方向边，设 z(x) 不大于 z(y)，并令 z 为 z(x)。第759篇使 x 的奇表度 k 至少为其方向度 d 加 z 减一。第757篇适用于此端，因为 d 至多十且 k 至多 d 加54。

    R >= 3306-57d-58z+2dz+(1+z)k
    R >= 3305-56d+z(3d-58)+z^2

方向边存在要求 d 为二至十的偶数。对每个 d，取最接近二次式顶点的整数，最低仍为2490或更高，排除假设。

## 两种覆盖的区别

奇表边靠相消得到对端容量，方向边靠复制给对端增加负担。共同覆盖允许同时使用这两种机制，却没有断言方向边本身也是奇表。

## 核验范围

Lean 检验单调代入与方向度、零行数的有限下界。

按原约束枚举一端奇表度，单独用另一端的零行下限，比较代入前后。

## 各方向分支的最小值

按原约束枚举一端奇表度，单独用另一端的零行下限，比较代入前后。

       d     lower     actual     k      z
       2      2517       2518     26     25
       4      2552       2552     26     23
       6      2569       2570     24     19
       8      2568       2568     24     17
      10      2549       2550     22     13
      12      2512       2512     22     11
      14      2457       2458     20      7

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P762.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S762
    theorem grid : forall  i : Fin 5, forall  j : Fin 58,
        let d := 2+2*i.val
        let z := j.val
        2490+56*d+58*z <= 3305+z*(3*d+z) := by decide +kernel
    theorem push (k d z R : Nat) (h : d+z <= k+1)
        (p : 3306+k+z*(k+2*d) <= R+57*d+58*z) :
        3305+z*(3*d+z) <= R+56*d+58*z := by
      have t := Nat.mul_le_mul_left z h
      simp only [Nat.mul_add, Nat.mul_left_comm z 2, Nat.mul_left_comm z 3] at p t 
        |-
      omega
    #print axioms grid
    #print axioms push
    end S762

