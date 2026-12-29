# 五圈外重列的回流费用

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

五圈例外仍迫使 P 加 m 至少143。决定性的额外费用来自圈外重列无法在彼此之间容纳的伙伴。

## V　副本下界与零副本检验

取第844篇五圈 W，圈外轻、重点数为 l、h。第843篇给 h 至少50。每个圈外重点的伙伴不能是轻点，否则该重点属于 W。故其至少54个伙伴中，在圈外最多安置 h 减一个。设从圈外重点到圈上的 H 边数为 j。

    h >= 50       h+l >= 270       j+h^2 >= 55h

令 T 为圈上真实副本关联数。圈外的奇修正端点每点最多预留九次，其余直接计价。圈上每份真实关联最多给六个 H 伙伴。二倍 l 与 j 支付不同的边，奇修正额外提供至多二倍 m 个端点。

    4l+9h+T <= 10P+9m        2l+j <= 6T+2m
    60(P+m) >= 26l+54h+j >= 7020+28h+j

若 h 至少55，末项至少8560。50至54时直接代入 j 下界也不低于8560，超过142倍60。这比只向圈上收取轻点的两次费用更强。

## 核验范围

Lean 合并外部预留、圈上费用和重列内部度上限。

固定最小的270个外点，逐个比较重列数。

## 重列数量与被迫返回的关联

固定最小的270个外点，逐个比较重列数。

       heavy    light    return   60N floor
          50      220       250        8670
          51      219       204        8652
          52      218       156        8632
          53      217       106        8610
          54      216        54        8586
          55      215         0        8560
          56      214         0        8588
          57      213         0        8616
          58      212         0        8644
          59      211         0        8672
          60      210         0        8700
          61      209         0        8728
          62      208         0        8756
          63      207         0        8784
          64      206         0        8812
          65      205         0        8840

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P845.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S845
    theorem returns (l h j T P m : Nat) (a : 50 <= h) (b : 270 <= l+h)
        (c : 55*h <= j+h*h) (d : 4*l+9*h+T <= 10*P+9*m)
        (e : 2*l+j <= 6*T+2*m) : 143 <= P+m := by
      by_cases q : 55 <= h
      * omega
      * have u := Nat.mul_le_mul_right (h-50) (show h <= 55 by omega)
        rw [Nat.mul_sub,Nat.mul_sub] at u
        have v := Nat.mul_le_mul_left h a
        have y := Nat.mul_le_mul_left 55 a
        omega
    #print axioms returns
    end S845

