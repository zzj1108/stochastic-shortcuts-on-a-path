# 全重列的孪生矛盾

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

方向为零且每个活动列至少58重时，彼得森副本数加奇修正表数至少142。

## II　副本重叠与奇修正

反设 N 即 P 加 m 至多141。第648、656篇保证 u 至少102。第817篇的十次预留也适用于整个 U，故 u 至多 N。每张奇表至少支付一次 p 或奇修正，因此

    29u <= B <= 30N-29m       m <= 43        t <= 21

末项由第817篇。外部中心奇表数 h 至多三十倍 N 减 u 的差加 m，因为每个外部关联只给三对。内部有序二阶接触 I 至少为二倍 B 减 h 的差。由宿主非主特征值上界七，内部一阶量 Q 至多七倍 u 加 u 平方除65，不超过十倍 u。

## 一条凹二次式

将这些界代入第816篇，保留最坏的外部修正项。

    20u >= f >= 223u-u^2-8460-86

于是203u 减 u 平方至多8546。在102至141上凹函数的两端值都超过8546，故不可能。

## 核验范围

Lean 从支撑、中心、二阶接触和孪生割约束直接推导矛盾。

按区间取最松的奇修正上限43及最大孪生类上限21，计算要求和允许的二重接触量之差。

## 最坏的孪生缺口

按区间取最松的奇修正上限43及最大孪生类上限21，计算要求和允许的二重接触量之差。

      first    last     min gap       argmin
        102     105        1744          105
        106     109        1700          109
        110     113        1624          113
        114     117        1516          117
        118     121        1376          121
        122     125        1204          125
        126     129        1000          129
        130     133         764          133
        134     137         496          137
        138     141         196          141

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P818.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S818
    theorem grid : forall  u : Fin 142, 102 <= u.val  -> 
        u.val*u.val+8546 < 203*u.val := by decide +kernel
    theorem heavy (u P m B h I Q t : Nat) (x : 102 <= u) (y : u <= P+m)
        (b : 29*u <= B) (p : B <= 30*P+m)
        (a : h+30*u <= 30*(P+m)+m) (c : 2*B <= I+2*h) (d : Q <= 10*u)
        (e : 116*u+I <= u*t+u*u+Q) (f : 78*t+1160 <= 20*(P+m)+m) :
        142 <= P+m := by
      by_cases w : P+m <= 141
      * have l : m <= 43 := by omega
        have k := Nat.mul_le_mul_left u (show t <= 21 by omega)
        rw [Nat.mul_comm u 21] at k
        have r := grid <u, by omega> x
        dsimp only at r
        omega
      * omega
    #print axioms grid
    #print axioms heavy
    end S818

