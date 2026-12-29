# 方向边的分组费用与奇偶补位

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

方向边给出的限制比单纯比较两端奇表度更细。各邻接方向所需费用可以相加，零行数为偶时还需增加一位。

## I　运输奇偶与局部消去

在 x 的原图邻域内放入 H 边。奇度点恰为 D(x)。由第753篇，所有 z(x) 个 V 零行邻点都有邻域 D(x)。因此对任意方向邻点 y，H 的 y 行中以 x 为中心的组至少有 z(x) 个伙伴且数目为奇。

    f(z)=z+1-(z mod 2)         k(y) >= sum_{x in D(y)} f(z(x))

同一个 y 的不同组不交，因为每对点只有一个共同中心。未记录方向的组有偶数条边，所以上式的差也为偶。

## 留给一个方向的容量

除 x 之外先为其他方向各保留一个伙伴，就得到下式。若 z(x) 为偶，右方还可减一。

    z(x) <= k(y)-d(y)+1

与第758篇不同，此处 xy 是原图边。两个单射不能互换使用。

## 核验范围

Lean 核验向上取奇数及任意方向列表的分摊。

在六个标号的角图中穷举边集，逐一核对与奇度点完全相连的偶度点集合。

## 小角图的实际费用

在六个标号的角图中穷举边集，逐一核对与奇度点完全相连的偶度点集合。

      copies   odd vertices     min odd degree    rounded
           0              2                  1          1
           0              4                  1          1
           0              6                  1          1
           1              2                  1          1
           1              4                  1          1
           2              2                  3          3
           2              4                  3          3
           3              2                  3          3
           4              2                  5          5

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P759.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S759
    def fee (z : Nat) := z+1-z%2
    theorem rounded (z n : Nat) (h : z <= n) (p : n%2=1) :
        fee z <= n  /\  1 <= fee z  /\  z <= fee z := by unfold fee; omega
    theorem add (L : List (Nat  x  Nat))
        (h : forall  p  in  L, p.1 <= p.2  /\  p.2%2=1) :
        (L.map (fun p => fee p.1)).sum <= (L.map Prod.snd).sum := by
      induction L with
      | nil => simp
      | cons p L ih =>
        have x := h p (by simp)
        exact Nat.add_le_add (rounded _ _ x.1 x.2).1
          (ih (fun q r => h q (by simp [r])))
    #print axioms rounded
    #print axioms add
    end S759

