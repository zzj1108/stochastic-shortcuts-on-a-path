# 小合度端点的方向排斥

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在对称方向且 R 至多2588时，每条方向边至少有一端的合度达到62。还可同时提取两个外端点费用。

## III　对称方向的总度与投影

采用第822篇的记号 K 等于 k 加 d。方向度正且 K 小于62时，k、d 均为二到60间偶数，d 不超过 k。取第826篇的 T 上限466，按第824篇逐式反演，取较大下界。记 f 为不小于输入的最小奇数。

    z+d >= k+2        2z+d >= 24        2f(z)+d >= 26

三个左端随 z 单调。反演返回99的情形已不可行，不会误删实际解。后两个下界需要分别计算，例如 d 等于八且 z 等于八时，两者同时取等。

## 从端点到覆盖

若两个小端点相连，第759篇给出下式，交换两端仍成立。相加与上面的第一式矛盾。所以可用方向度正且 K 至少62的点覆盖方向边。这里不纳入方向度为零的点。

    z(x)+d(y) <= k(y)+1

## 核验范围

Lean 验证反演后的全网格、向上奇数补位及两端矛盾。

各列分别取最低值。最后三列使用同一组可行行，极小值未必在同一点实现。

## 合度不足62的可行点

各列分别取最低值。最后三列使用同一组可行行，极小值未必在同一点实现。

       d   number   z+d-k    2z+d    2f+d
       2       21       2      26      28
       4       19       5      26      26
       6       17       7      26      28
       8       15       8      24      26
      10       13       8      26      28
      12       11       9      30      30
      14        9      10      34      36
      16        8      11      38      38
      18        6      14      46      48
      20        4      17      54      54
      22        3      22      66      68
      24        1      30      84      86

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P827.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S827
    def need (p q b : Nat) :=
      if 57*q <= b then 0 else if q <= p then 99 else (57*q-b-1)/(q-p)+1
    def floorZ (k d T : Nat) :=
      max (need (2*k+d) (min 112 (58+k-d)) (2588+56*k))
          (need (2*(k+d)) (min 114 (58+2*k)) (2588+T+56*(k+d)))
    def f (z : Nat) := z+1-z%2
    theorem costs : forall  i j : Fin 30,
        let k := 2*i.val+2
        let d := 2*j.val+2
        let z := floorZ k d 466
        d <= k  ->  k+d < 62  ->  k+2 <= z+d  /\  24 <= 2*z+d  /\  26 <= 2*f z+d :=
         by
      decide +kernel
    theorem mono (x y : Nat) (p : x <= y) : f x <= f y := by unfold f; omega
    theorem cover (k d z a b r : Nat) (x : k+2 <= z+d) (y : a+2 <= r+b)
        (p : z+b <= a+1) (q : r+d <= k+1) : False := by omega
    #print axioms costs
    #print axioms mono
    #print axioms cover
    end S827

