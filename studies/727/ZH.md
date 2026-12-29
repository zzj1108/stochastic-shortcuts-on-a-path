# 把低度外点的两端费用分开

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

令 W 为内部度至少58减 a 的活动点。若 W 外所有奇表度超过 a 的点都达到 K，则在零方向、小于2460张奇表的非空分支，二倍 B 至少为 K 乘58减 w 再加四倍 u 减58的差，其中 K 至少四且 w 不超过58。

## III　零方向支撑与列重

在第722篇中取阈值 a。记 W 外轻点数为 l、重点数为 h。则 w 加 h 至少58。所有外部轻点的 H 邻点都在 W，因为 k(x) 加 q(y) 至少58。因此这些轻点的奇表度数之和至少为二倍 l，并且 W 内各点的总度也至少为二倍 l。

两项使用同一批边的不同端点，在总度中可同时收费。第三组重点不参与前两笔。

    2B >= Kh+4l = 4(u-w)+(K-4)h
    2B >= K(58-w)+4(u-58)

若 K 大于四，等号要求外部重列恰为58减 w 个，轻点全为二度，W 的全部度数都指向外部轻点。因此任何 W 内奇表边都使总费用再增加至少二。

## 核验范围

Lean 验证三个不交点集的费用合成。

固定三种支撑规模，独立遍历允许的重列数。

## 外部重列数的单调性

固定三种支撑规模，独立遍历允许的重列数。

        u    w    K   heavy   minimum total
      260    5   56      53            3776
      260    5   56      54            3828
      260    5   56      55            3880
      260    5   56      56            3932
      260    5   56      57            3984
      271    5   54      53            3714
      271    5   54      54            3764
      271    5   54      55            3814
      271    5   54      56            3864
      271    5   54      57            3914
      739   27   42      31            4026
      739   27   42      32            4064
      739   27   42      33            4102
      739   27   42      34            4140
      739   27   42      35            4178

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P727.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S727
    theorem price (w h l K B u : Nat) (n : w+h+l=u) (s : w <= 58)
        (r : 58 <= w+h) (k : 4 <= K) (b : K*h+4*l <= 2*B) :
        K*(58-w)+4*(u-58) <= 2*B := by
      have a := Nat.mul_le_mul_left (K-4) (show 58-w <= h by omega)
      have q := Nat.mul_le_mul_right h k
      rw [Nat.sub_mul,Nat.sub_mul] at a
      omega
    #print axioms price
    end S727

