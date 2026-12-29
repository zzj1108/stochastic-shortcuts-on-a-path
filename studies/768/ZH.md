# 三个覆盖区间及全部整数证书

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若正奇表数至多1206，所构造的共同覆盖至多24点。证明在小段仅使用覆盖内可容纳的边数，在大段改用复制费用。

## II　两张图的共同覆盖

令 W 为第761、762篇共同覆盖，w 为其大小。每点奇表度至少十二，故由总度上限2412先有 w 至多201。记 K 为覆盖内的奇表度总和。每条奇表至多贡献一次基本量，内部边再贡献一次。

    M=w(w-1)        K<=2412        2K<=2412+M

合并第766、767篇，任何可行的 w 都必须同时满足三式。

    1584w <= 26532+21M
    792w <= 26532+5M
    432w <= 28944+M

从25至49第一式失败，从50至89第二式失败，从90至201第三式失败。每段也可由左减右为凹二次式只查两端。

当 w 为24时第一式尚有余量，下一篇保留未用的原图边进一步检验。

## 核验范围

Lean 核验全部202种大小并使用合计假设导出上限。

逐一计算每个区间指定证书的最小余量和最差位置。

## 分段排除的最小余量

逐一计算每个区间指定证书的最小余量和最差位置。

       first   last     worst    minimum gap
          25     49        25            468
          50     89        50            818
          90    201        90           1926

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P768.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S768
    def allowed (w : Nat) : Bool :=
      let M := w*(w-1)
      decide (1584*w <= 26532+21*M  /\  792*w <= 26532+5*M  /\  432*w <= 28944+M)
    theorem scan : forall  i : Fin 202, allowed i.val=true  ->  i.val <= 24 := by 
        decide +kernel
    theorem bound (w K R : Nat) (r : R <= 2412) (a : 12*w <= K)
        (b : K <= R) (c : 2*K <= R+w*(w-1))
        (e : 792*w <= 11*K+5*(w*(w-1))) (f : 432*w <= 12*R+w*(w-1)) : w <= 24 := by
      apply scan <w,by omega>
      unfold allowed
      exact decide_eq_true (by dsimp; omega)
    #print axioms scan
    #print axioms bound
    end S768

