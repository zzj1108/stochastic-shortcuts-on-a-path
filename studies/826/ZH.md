# 方向总度的三次收紧

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

当 D 对称且 R 至多2588时，方向总度 T 至多466。每一步的局部前提由上一步产生。

## III　对称方向的总度与投影

第823篇高区取方向度至少六，令 w 为点数，h、l 分别为内外两区的方向度总和。先用逐点 d 不超过 k 得 T 至多 R。设第825篇一行的截距为 a，斜率系数为 b，单价下界为 p。

    p w <= R       120l+a w <= 10R+b h

对三行，w 依次至多184、92、80。把 w 平方放宽成各上限乘 w，则高区内部有向边数的上界为下式第一项。第二项乘积在三行均成立。

    65h <= 65l+(455+cap)w       (120+b)(455+cap) <= 130a

因此第823篇给一百二十减 b 的差乘 T 至多二十倍 R。除数依次为70、96、111，向下取整恰得739、539、466。所有上限使用同一高区。

## 核验范围

Lean 由分段定价的总量与一次谱混合逐步导出三个上限。

逐个高区规模检查所用谱系数的余量，并列出有理预算取整的余数。

## 三次线性组合

逐个高区规模检查所用谱系数的余量，并列出有理预算取整的余数。

      cap in    w cap    min slope gap   cap out   remainder
        2588      184              570       739          30
         739       92              532       539          16
         539       80             1185       466          34

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P826.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S826
    theorem reduce (R T w h l : Nat) (a : R <= 2588) (b : T=h+l)
        (u : 65*h <= 65*l+455*w+w*w) (v : T <= R)
        (p : T <= 2588  ->  14*w <= R  /\  120*l+840*w <= 10*R+50*h)
        (q : T <= 739  ->  28*w <= R  /\  120*l+610*w <= 10*R+24*h)
        (r : T <= 539  ->  32*w <= R  /\  120*l+540*w <= 10*R+9*h) :
        T <= 739  /\  T <= 539  /\  T <= 466 := by
      obtain <_,p1> := p (by omega)
      have x := Nat.mul_le_mul_right w (show w <= 184 by omega)
      have m : T <= 739 := by omega
      obtain <_,p2> := q m
      have y := Nat.mul_le_mul_right w (show w <= 92 by omega)
      have n : T <= 539 := by omega
      obtain <_,p3> := r n
      have z := Nat.mul_le_mul_right w (show w <= 80 by omega)
      omega
    #print axioms reduce
    end S826

