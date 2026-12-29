# 第二层伙伴与第三层的二十七重见证

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

第二层若有一个奇表伙伴仍在第二层且奇表度为二，原点的28个第三层邻点中至少27个产生非零投影。

## III　整体费用与奇修正

沿用第773至776篇。取 Y 中的 y，若存在 Y 中的 H 邻点 p 且 k(p) 为二，称 y 有见证。对于 z 属于 Z 且邻接 y，AH 在 z,p 位置已经由 y 贡献一。能消去它的只有 p 的另一伙伴。

这个伙伴与 y 至多有一个共同邻点。若有见证的点数为 a，AH 的非零 Z 行数为 n，第773篇给

    27a <= 29n

## 没有见证的位置

记 t 为从 X 指向 Y 的奇方向数。t 至多为 Y 的奇表度总和。有见证者先计二倍 a，全部 Y 度超过二的部分合计至多二倍 s。其余点通往 X 或 Z 的 H 边每条至少消耗一份非割关联，至多二倍 s。

无见证点在 Y 的伙伴都至少四度，因为正度为偶。这样的伙伴总度至多为其超过二的部分的两倍，即至多四倍 s。因此

    t <= 2a+8s

## 核验范围

Lean 检查相消例外、层间双计数及总方向预算。

用小集合穷举能命中不同第三层邻点的消去方案，再计算28点公式。

## 任意伙伴度的见证数

用小集合穷举能命中不同第三层邻点的消去方案，再计算28点公式。

     partner k    other partners     forced rows
             2                 1              27
             4                 3              25
             6                 5              23
             8                 7              21
            10                 9              19
            12                11              17
            14                13              15
            16                15              13
            18                17              11
            20                19               9
            22                21               7
            24                23               5
            26                25               3
            28                27               1
            30                29               0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P777.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S777
    theorem count (a n s t E H L : Nat)
        (e : E <= 2*s) (h : H <= 2*E) (l : L <= 2*s)
        (p : t <= 2*a+E+H+L) (u : 27*a <= 29*n) :
        t <= 2*a+8*s  /\  27*t <= 58*n+216*s := by omega
    theorem exception (q h : Nat) (p : 28 <= q+h) (a : h <= 1) :
        27 <= q := by omega
    #print axioms count
    #print axioms exception
    end S777

