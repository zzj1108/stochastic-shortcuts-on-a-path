# 奇表覆盖的平方缺口

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若方向对称且奇表数至多1206，每条奇表边至少一端满足方向度达到十二，或者奇表度超过方向度加54。

## II　两张图的共同覆盖

令 R 为二倍奇表数。取 W 为摘要所述两类点之并。若奇表边 xy 两端都在外，选奇表度较大的一端 x，记其度 k，方向度 d，零行邻点数 z。第758篇使 z 至多 k 减一。

第757篇先迫使 k 加二倍 d 小于58。因此增大 z 会降低所要求的 R。代入最大允许值，得到

    R >= 3364-59d+k^2+(2d-58)k
    R >= 2523-d-d^2+(k+d-29)^2

两个度均偶，平方项至少一。由于 d 至多十，故 R 至少2414，与 R 至多2412矛盾。

## 一个局部极限

只用此端点测试时，d 为十且 k 取十八或二十均可达到2414。总奇表数的偶性仍将下一候选 R 推至2416。

## 核验范围

Lean 检查端点替换及全部低度平方预算。

对每个方向度枚举正偶根度和对端允许的零行数，给出所需的二倍奇表数。

## 平方下界取整

对每个方向度枚举正偶根度和对端允许的零行数，给出所需的二倍奇表数。

        d    minimum R    even k    z
        0         2524        28   27
        2         2518        26   25
        4         2504        24   23
        6         2482        22   21
        8         2452        20   19
       10         2414        18   17
       12         2368        16   15
       14         2314        14   13
       16         2260        16   15

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P761.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S761
    def val (k d : Nat) := 3364+k*(k+2*d)
    theorem grid : forall  i : Fin 6, forall  j : Fin 33,
        2414+59*(2*i.val)+58*(2*j.val) <= val (2*j.val) (2*i.val) := by decide 
        +kernel
    theorem push (k d z R : Nat) (p : z < k) (a : k+2*d <= 58)
        (b : 3306+k+z*(k+2*d) <= R+57*d+58*z) :
        val k d <= R+59*d+58*k := by
      have e := Nat.mul_le_mul_left (k-(z+1)) a
      rw [Nat.sub_mul,Nat.sub_mul, Nat.add_mul, Nat.add_mul] at e
      have g := Nat.mul_le_mul_right (k+2*d) (show z+1 <= k by omega)
      rw [Nat.add_mul] at g
      unfold val
      omega
    #print axioms grid
    #print axioms push
    end S761

