# 角图关联的割内余量

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在58点固定割侧的情形，奇表数超过1624的部分精确支付非割关联及割边上的偶数重复。

## III　整体费用与奇修正

采用第773篇的 X、Y、Z 三层。以 B 为奇表数，s 为 B 减1624。每张奇表在其中心给两个有向关联，从中心指向表的两个端点。每条割边只有一个方向为奇，先保留那个方向上的一个关联。

    2B=3248+2s

由此其余关联总共二倍 s。令 k 为奇表度，d 为方向出度。对任一点 v，k 是流入关联数，d 至多流出关联数。割在 Y 点有两条，在 Z 点没有。

    w(v)=k(v)+d(v)-2[v in Y]       v in Y union Z

因此 w 非负，且在两层上合计至多四倍 s，因为每个额外关联最多在两端各增加一次。另有 Y 上 k 超过二的总量加 Z 上 k 总量至多二倍 s，此处只计算入端。

## 核验范围

Lean 对任意列表证明关联数的奇偶分拆，并核验两层总额。

枚举六点角图及若干割标记，比较有向关联、奇方向数与重复数。

## 角内指示的直接枚举

枚举六点角图及若干割标记，比较有向关联、奇方向数与重复数。

     labelled   edge sets     max residual   min residual
            0       32768               30              0
            1       32768               29              0
            2       32768               28              0
            3       32768               27              0
            4       32768               26              0
            5       32768               25              0
            6       32768               24              0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P774.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S774
    theorem parity (L : List Nat) :
        L.sum=(L.map (fun n => n%2)).sum+2*(L.map (fun n => n/2)).sum := by
      induction L with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons,List.sum_cons]; omega
    theorem layers (s i j k t : Nat) (p : i <= 2*s) (q : j <= 2*s)
        (e : k+t <= 3248+i+j) : k+t <= 3248+4*s := by omega
    #print axioms parity
    #print axioms layers
    end S774

