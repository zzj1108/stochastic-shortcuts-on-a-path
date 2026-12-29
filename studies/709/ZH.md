# 方向边只能使用有缺损的交叉列

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

当奇表图 H 有一个小于58点的极小覆盖时，覆盖外方向图的度数和至多为覆盖乘积余量乘以59减覆盖大小的差。

## I　矩形消去与小覆盖

H 标记偶运输数为奇的无序非边，B 为其边数。按第655、660篇，方向矩阵 D 是 AH 在原图边上的限制，当 B 至多1424时对称。以下只要求对称。取极小覆盖 W，L 为补，大小记 w 与其余。

设 xy 是 D 在 L 内的一条边。方向 yx 要求一条跨边 xi，其中 i 在 W 且邻接 y。反向同理，故 x 本身也邻接 W。不同有向位置不复用跨边，因为 x 和 i 唯一确定共同中心 y。

设 i 的交叉度为 c，记 g 为58减 w。若 c 等于 g，第702篇给出的核字必含整个 W 且恰重58，同时含 x。第708篇的独立性与 x 邻接 W 矛盾。

因此只需对 c 大于 g 的列计费。坏列数不超过全部交叉余量，内部边再占用预算。若外部方向图有 h 条边，得到

    2h <= sum_{c>g} c <= (g+1)(B-wg)

## 核验范围

Lean 证明完整列排斥和逐列费用的列表汇总。

在不同预算上限下比较交叉度总量与缺损列的较小上限。

## 各覆盖规模的方向资源

在不同预算上限下比较交叉度总量与缺损列的较小上限。

     w   cap    gap   surplus    available
    24   840     34        24          840
    24   842     34        26          842
    24   850     34        34          850
    24   860     34        44          860
    24   870     34        54          870
    25   840     33        15          510
    25   842     33        17          578
    25   850     33        25          850
    25   860     33        35          860
    25   870     33        45          870
    26   840     32         8          264
    26   842     32        10          330
    26   850     32        18          594
    26   860     32        28          860
    26   870     32        38          870
    27   840     31         3           96
    27   842     31         5          160
    27   850     31        13          416
    27   860     31        23          736
    27   870     31        33          870
    28   840     30         0            0
    28   842     30         2           62
    28   850     30        10          310
    28   860     30        20          620
    28   870     30        30          870
    29   842     29         1           30
    29   850     29         9          270
    29   860     29        19          570
    29   870     29        29          870

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P709.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S709
    def spend (g c : Nat) := if g < c then c else 0
    theorem charge (g c : Nat) (_p : g <= c) :
        spend g c <= (g+1)*(c-g) := by
      unfold spend
      split
      * have b := Nat.mul_le_mul_left g (show 1 <= c-g by omega)
        rw [Nat.mul_one] at b
        rw [Nat.add_mul,Nat.one_mul]; omega
      * omega
    theorem sums (g : Nat) (l : List Nat) (h : forall  c  in  l, g <= c) :
        (l.map (spend g)).sum <= (g+1)*(l.map (fun c => c-g)).sum := by
      induction l with
      | nil => simp
      | cons a t ih =>
        have q := charge g a (h a (by simp))
        have k := ih (fun c v => h c (by simp [v]))
        simp only [List.map_cons,List.sum_cons,Nat.mul_add]
        omega
    #print axioms charge
    #print axioms sums
    end S709

