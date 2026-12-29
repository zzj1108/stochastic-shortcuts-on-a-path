# 中段支撑的列重禁区与整数证书

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

方向为零且活动集大小在260至759之间时，奇表数至少1858。证书用列重禁区两侧的端点，避免逐图搜索。

## III　零方向支撑与列重

设 B 低于1858。按第696篇，每个正偶度 k 满足 u 至少为一加 k 乘59减 k 的积。选取 a 和 K 使中间偶数全部违反该式。只需检查 a 加二与 K 减二，因为二次函数向下凹。

    1+k(59-k) <= u       k <= a or k >= K

给定 a，取 W 为 q 至少58减 a 的活动点。若它包含 w 加一个点，它们在 U 中的邻域两两交至多一。因此只要下式成立就能使用上限 w。

    (w+1)(58-a) > u+w(w+1)/2

以 u 为271为例，a 为四，K 为54，六个邻域的并至少309，故 w 为五。第727篇给二倍 B 至少为54乘53加四乘213，等于3714。其他输入的费用不低于此。B 是偶数，故至少1858。

## 核验范围

Lean 逐一检查500个支撑数上的间隔端点、邻域并及费用下界。

程序枚举每个偶重量，并在参数改变时输出一行。

## 阈值改变的位置

程序枚举每个偶重量，并在参数改变时输出一行。

       u   light max   heavy min    W cap    total floor
     260           4          56        5           3776
     271           4          54        5           3714
     309           4          54        6           3812
     319           6          54        6           3852
     343           6          54        7           3894
     365           6          52        7           3880
     388           6          52        8           3920
     409           8          52        8           4004
     414           8          52        9           3972
     451           8          50        9           4022
     455           8          50       10           3988
     491          10          50       11           4082
     510          10          50       12           4108
     529          10          48       12           4092
     546          10          48       13           4112
     565          12          48       14           4140
     585          12          48       15           4172
     599          12          46       15           4142
     616          12          46       16           4164
     631          14          46       17           4178
     639          14          46       18           4164
     661          14          44       18           4172
     665          14          44       19           4144
     689          16          44       21           4152
     693          16          44       22           4124
     713          16          44       23           4160
     715          16          42       23           4098
     732          16          42       24           4124
     739          18          42       27           4026
     742          18          42       28           3996
     754          18          42       29           4002

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P728.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S728
    def a (u : Nat) :=
      if u < 319 then 4 else
      if u < 409 then 6 else
      if u < 491 then 8 else
      if u < 565 then 10 else
      if u < 631 then 12 else
      if u < 689 then 14 else
      if u < 739 then 16 else 18
    def K (u : Nat) :=
      if u < 271 then 56 else
      if u < 365 then 54 else
      if u < 451 then 52 else
      if u < 529 then 50 else
      if u < 599 then 48 else
      if u < 661 then 46 else
      if u < 715 then 44 else 42
    def w (u : Nat) :=
      if u < 309 then 5 else
      if u < 319 then 6 else
      if u < 343 then 6 else
      if u < 388 then 7 else
      if u < 414 then 8 else
      if u < 455 then 9 else
      if u < 491 then 10 else
      if u < 510 then 11 else
      if u < 546 then 12 else
      if u < 565 then 13 else
      if u < 585 then 14 else
      if u < 616 then 15 else
      if u < 631 then 16 else
      if u < 639 then 17 else
      if u < 665 then 18 else
      if u < 689 then 19 else
      if u < 693 then 21 else
      if u < 713 then 22 else
      if u < 732 then 23 else
      if u < 739 then 24 else
      if u < 742 then 27 else
      if u < 754 then 28 else 29
    def v (x : Nat) := 1+x*(59-x)
    def req (u : Nat) := K u*(58-w u)+4*(u-58)
    def ok (u : Nat) := decide (a u+4 <= K u  /\  K u <= 58  /\ 
        u < v (a u+2)  /\  u < v (K u-2)  /\  w u <= 58  /\ 
        2*u+w u*(w u+1) < 2*(w u+1)*(58-a u)  /\  3714 <= req u)
    theorem scan : forall  i : Fin 500, ok (260+i.val)=true := by decide +kernel
    theorem middle (u B : Nat) (l : 260 <= u) (r : u < 760)
        (h : ok u=true  ->  req u <= 2*B) (p : B%2=0) : 1858 <= B := by
      have c := scan <u-260,by omega>
      dsimp only at c
      rw [show 260+(u-260)=u by omega] at c
      have x := h c
      have y := of_decide_eq_true c
      omega
    #print axioms scan
    #print axioms middle
    end S728

