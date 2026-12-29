# 对称方向的两区定价原理

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

按方向度是否达到六划分顶点。局部费用的两条直线与原图混合估计共同给出方向总度上界。

## III　对称方向的总度与投影

沿用第822篇，记费用 p 等于 k 加 dz。只取方向度 d 正的点求和。由第763篇，所有 dz 的和恰是 V 零行点的 H 度总和。零行点方向度为零，所以总费用至多 R。

取高区 d 至少六，大小 w，内外两区的方向度和分别为 h、l。宿主非主特征值至多七，故高区内部有向边数至多七倍 w 加 w 平方除65。每条向外的方向边也在外部计一次。

    T=h+l         65h <= 65l+455w+w^2

## 消去未知的区域规模

设低区费用至少为 c 倍 d，高区费用加 b 倍 d 至少 a。三系数用相同倍数放大。若有高区的最低单价，先由 R 限制 w。选择 a 使下式第二项成立。

    scaled R + b h >= c l + a w       (b+c)(h-l) <= 2a w
    (c-b)T <= 2 scaled R

后续三次替换都用这一消元。高区为空时同样适用，不涉及除以 w。

## 核验范围

Lean 证明一般整数消元式及单独的混合替换。复制守恒见第763篇。

比较谱估计与仅由最大度得到的界，报告有向内部边数。

## 高区规模的混合上限

比较谱估计与仅由最大度得到的界，报告有向内部边数。

        size     spectral     regular      saving
           1            7          57          50
           8           56         456         400
          16          115         912         797
          30          223        1710        1487
          50          388        2850        2462
          65          520        3705        3185
          80          658        4560        3902
          85          706        4845        4139
          92          774        5244        4470
         115         1008        6555        5547
         135         1225        7695        6470
         165         1573        9405        7832
         184         1808       10488        8680
         210         2148       11970        9822

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P823.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S823
    theorem eliminate (r a b c w h l : Nat) (p : b <= c)
        (x : c*l+a*w <= r+b*h) (y : (b+c)*h <= (b+c)*l+2*(a*w)) :
        (c-b)*(h+l) <= 2*r := by
      rw [Nat.sub_mul]
      have u := Nat.mul_le_mul_right (h+l) p
      simp only [Nat.add_mul,Nat.mul_add] at x y u |-
      omega
    theorem mixing (w h l cap : Nat) (a : w <= cap)
        (b : 65*h <= 65*l+455*w+w*w) :
        65*h <= 65*l+(455+cap)*w := by
      have t := Nat.mul_le_mul_right w a
      rw [Nat.add_mul]
      omega
    #print axioms eliminate
    #print axioms mixing
    end S823

