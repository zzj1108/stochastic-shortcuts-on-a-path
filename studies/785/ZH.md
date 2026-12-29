# 在负六附近控制对数损失

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

给出剩余谱的逐点下界，将小于一的平移距离显式纳入。证明仅需一条对数切线和一个负判别式。

## IV　全偶表的谱约束

设 y 为 x 加六，v 为 y 的绝对值，u 为第783篇的多项式。目标为 v 正且不超过一时的下式，所有对数取自然底。

    u=6y^2-183y+79        u^2 >= 2800+4374 log v

从零至三分之一积分二除以一减平方，得二的对数。仅取正级数前两项给56除81的下界。若 v 不超过一半，右端已小于零。

## 半点切线

余下区间有 log v 至多二倍 v 减一再减 log 二。因此只需不小于8748v 减4598。正 y 时负 u 至少177v 减79，因六倍 v 平方不超过六倍 v。负 y 时 u 更大。这一线性量在区间上为正。

    (177v-79)^2-8748v+4598 = 31329v^2-36714v+10839

二次式首项正，判别式为负10382328，故严格为正。这保留了对数下界所需的余量。

## 核验范围

Lean 核验整数判别式和有理常数。实对数估计与连续区间证明在正文。

保持其余系数固定，扫描一次下界的斜率，输出四倍首尾积减一次系数平方。

## 判别式的稳定区间

保持其余系数固定，扫描一次下界的斜率，输出四倍首尾积减一次系数平方。

       slope     positive margin     certified
         170           -14941264         False
         171           -11433960         False
         172            -7889872         False
         173            -4309000         False
         174             -691344         False
         175             2963096          True
         176             6654320          True
         177            10382328          True
         178            14147120          True
         179            17948696          True
         180            21787056          True
         181            25662200          True
         182            29574128          True
         183            33522840          True

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P785.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S785
    theorem margin : 4*31329*10839=36714*36714+10382328  /\ 
        4374*56=3024*81  /\  4374+3024=2800+4598  /\ 
        177*177=31329  /\  2*177*79+8748=36714  /\ 
        79*79+4598=10839 := by decide
    theorem clear (x y : Int)
        (a : 0 <= (62658*x-36714*y)*(62658*x-36714*y))
        (b : 0 <= y*y) :
        0 <= 31329*(x*x)-36714*(x*y)+10839*(y*y) := by
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm x 62658,
        Int.mul_left_comm y 62658,Int.mul_left_comm x 36714,Int.mul_left_comm y 
        36714,
        Int.mul_comm y x] at a
      omega
    #print axioms margin
    #print axioms clear
    end S785

