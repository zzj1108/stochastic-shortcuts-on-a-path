# 五圈伙伴集强制全部轻列二重

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在260至286点区间，若伙伴集含圈，支撑至少275。此处连圈上的轻点也必须二重。

## V　副本下界与零副本检验

沿用第843篇，轻点的 H 伙伴并 W 至多五点，因为六个54邻域至少占309点。若有圈，则 W 恰为诱导五圈。外点至多邻接一个圈点，否则会有三圈或四圈。

由于方向为零，轻点的伙伴可按共同中心成对分组。每一对在圈上不相邻，中心是圈上唯一的中间点。对外部轻点只有一个可用中心，在该中心只有两名圈邻点，所以轻点至多二重。

## 内部根为何也受限

若轻点在 W 上，其 H 伙伴只能是圈内与之不邻的两点，仍至多二重。轻点度正且偶，故全为二重。每个 W 点都被某个轻点使用，因此全部至少有56个活动邻点。相邻点的邻域不交，五组中只有五对可能交叠。

    u >= 5(56)-5 = 275

此处用到全部轻点的伙伴并，不必要求圈外轻点单独用满五个位置。

## 核验范围

Lean 核验点位与配对容量，程序逐个比较五圈内外的可能中心。

内部根排除自身与两邻点，外部根只能通过一个圈点形成配对。

## 五圈标号上的可用配对

内部根排除自身与两邻点，外部根只能通过一个圈点形成配对。

       position  root/center   pairs    max disjoint
         inside            0       0               0
         inside            1       0               0
         inside            2       0               0
         inside            3       0               0
         inside            4       0               0
        outside            0       1               1
        outside            1       1               1
        outside            2       1               1
        outside            3       1               1
        outside            4       1               1

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P844.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S844
    theorem light (k : Nat) (p : 0 < k) (q : k%2=0)
        (r : k <= 5-3  \/  k/2 <= 1) : k=2 := by omega
    theorem cycle (u w : Nat) (a : u <= 286) (b : 6 <= w  ->  309 <= u)
        (c : 5 <= w) (d : w=5  ->  5*56 <= u+5) :
        w=5  /\  275 <= u := by omega
    #print axioms light
    #print axioms cycle
    end S844

