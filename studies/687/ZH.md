# 对重叠邻域计数的两次谱估计

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

第685篇要求控制两个邻接数之和。这里允许两组点完全重叠，用同一个邻接算子的二阶估计依次限制坏方向集和双重计数集。保留尾集补集因子可以在取整之前减小误差。

## 1　中心化向量

取 n 为3250。原图 A 在常数向量正交补上的算子范数为八，因为其余特征值是七和负八。取点集 S、C，大小分别为 s、c，向量 v 是两个示性向量之和。重叠处取二。

    sum v=s+c      sum v^2=s+c+2 card(S intersect C) <= s+3c

令 W 为 Av 至少达到门槛 57 减 k 的点集，大小 w。若门槛高于均值，分别将 W 的示性向量及 v 减去各自均值，对内积应用柯西不等式。

    a=n(57-k)-57(s+c)       p=64[n(s+3c)-(s+c)^2]
    w a^2 <= (n-w)p        w <= floor(np/(p+a^2))

确实未平方前的下界为 wa 除以 n，两个范数平方分别为 w 乘补集大小除以 n 和至多 p 除以64n。若 w 为零直接成立。

## 2　第一次输入不能用第二次的集

固定异常端点集 S。用 U(s,c,k) 表示上面的向下取整。第一次只输入 S，即取 c 为零，得到好邻点数至多 k 的方向点集 C 的大小上限 D。第二次才加入 C。

    D=U(s,0,k)       w <= U(s,D,k)

第二次用上限 D 替换实际 c，需要核对单调性。若两倍 s 加 c 加 D 不超过三倍 n，方括号内的增量等于 D 减 c 再乘三倍 n 减两倍 s 减 c 减 D，非负。同时 a 下降，只要最终 a 仍为正便可放宽。

## 3　与分开估计的差别

若某点同时邻接 S 和 C 中的同一成员，两个方向各需计一次。直接把并集作为输入会少计。使用两组示性向量之和，可以在保持门槛不变的情况下将全部相关性放入交集项。这里取交集至多 c 的最坏值，未使用独立性。

## 4　核验

Lean 从清分母后的混合式得到整数尾界，并证明放宽方向。程序对样本中每个允许的 c 验证取整上限及下一个整数的失败。谱范数来自原图参数。

## 双层邻接的尾界

比较第一次与第二次估计，最后一列是清除分母后的第二次均值差。

         s    k       C       W       gap
       800    6      27      31    118611
       800    7      29      34    115247
       800    8      31      36    111883
      1200    6      53      65     94329
      1200    7      56      70     90908
      1200    8      60      76     87430
      1600    6      95     135     69135
      1600    7     104     153     65372
      1600    8     114     175     61552
      1800    6     130     212     55740
      1800    7     144     249     51692
      1800    8     160     298     47530
      1900    6     153     276     48729
      1900    7     172     336     44396
      1900    8     193     417     39949
      2057    6     203     464     36930
      2057    7     231     608     32084
      2057    8     265     830     26896

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P687.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S687
    def energy (s c : Nat) := 64*(3250*(s+3*c)-(s+c)^2)
    def gap (s c k : Nat) := 3250*(57-k)-57*(s+c)
    def upper (s c k : Nat) :=
      3250*energy s c/(energy s c+(gap s c k)^2)
    theorem ratio (w p a : Nat) (pos : 0 < a)
        (le : w <= 3250) (h : w*a^2 <= (3250-w)*p) :
        w <= 3250*p/(p+a^2) := by
      have q := Nat.mul_le_mul_right p le
      have r : 0 < a^2 := Nat.pow_pos pos
      apply (Nat.le_div_iff_mul_le (show 0 < p+a^2 by omega)).mpr
      rw [Nat.mul_add]
      rw [Nat.sub_mul] at h
      omega
    theorem twoStage (w s c k : Nat)
        (pos : 0 < gap s c k)
        (le : w <= 3250)
        (h : w*(gap s c k)^2 <= (3250-w)*energy s c) :
        w <= upper s c k := ratio w _ _ pos le h
    theorem relax (w x y p q : Nat) (le : w <= 3250)
        (large : 0 < y) (a : y <= x) (b : p <= q)
        (h : w*x^2 <= (3250-w)*p) :
        w <= 3250*q/(q+y^2) := by
      have s := Nat.mul_le_mul_left w (Nat.mul_le_mul a a)
      have t := Nat.mul_le_mul_left (3250-w) b
      rw [Nat.pow_two] at h
      exact ratio _ _ _ large le (by rw [Nat.pow_two]; omega)
    #print axioms ratio
    #print axioms twoStage
    #print axioms relax
    end S687

