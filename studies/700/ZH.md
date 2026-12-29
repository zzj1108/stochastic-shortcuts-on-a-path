# 彼得森计数的822界、交换平衡与零副本障碍

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在假设的57度直径二摩尔图中，若 P 计彼得森副本，d 计有非零交换修正的分离表，则三十倍 P 加 d 至少822。逐表修正全零时至少有116个副本。本文给出这两个结论的不同前提，分析等号与零副本所要求的修正规模。

## 1　逐表记账与两种奇偶

原图参数为 (3250,57,0,1)。每条无序非边有一张表，e 计3080个分离选择中的偶运输，T 是这些置换的二循环总数，p 计含这对点的诱导彼得森顶点集。沿用第443篇及修订第621篇的双计数。

    delta=T-e        e+p+delta=1540        sum p=30P

用 b 计 e 偏离1540的表，B 计 e 为奇的表，d 计非零修正，m 计奇修正。沿用第680篇的非负损失 L，即逐表将 p 加非零修正指示量，再减偏差指示量后求和。

    b+L=30P+d       B <= b       B <= 30P+m

## 2　全偶与有奇表的两条证明

若 B 为零，第681至688篇以赋号矩阵、偏差支撑和谱估计给出 b 至少2058。未修正的偏差至少消耗两份副本。奇修正表不论有无偏差都至少消耗一份。再用第689、690篇的端点计费与剥离得

    B=0  ==>  30P+2d >= 4116+m       5P+2d >= 2084

若 B 正，第691至695篇用相消行预算、二十八点覆盖及偶性取整给出 B 至少822。若方向为零，第696至699篇另得 P 加 m 至少116。特别是 m 至多四时，第660篇使方向图对称、度数偶且边数至多四。非空则含圈，与原图围长五矛盾。

    B>0  ==>  30P+m >= 822       m <= 4  ==>  P+m >= 116  (B>0)

若 d 为零，必有 m 为零。前支的副本下界为417，后支为116，统一保证取116。若只知 m 为零，前支仍需保留 d。

## 3　全局下界与等号的结构

合并两支并保留损失得

    30P+d >= 822+L        b >= 822

若三十倍 P 加 d 恰为822，只能在有奇表的分支。全部不等式同时取等，迫使 B 与 b 均为822，L 为零，且 m 等于 d。故 P 至多27且 m 至少12。逐表损失非负，每张偏差表恰好消耗一次副本出现或一次修正，其他表无消耗。

特别地，不同副本间无共同非边。交集若有三点则有一对不相邻，故至多共享一条边。若等号时方向为零，代入 P 加 m 至少116得二十九倍 P 至多706，即 P 至多24。

## 4　零副本究竟要求什么

若 P 为零，逐表 p 全零，故 B 等于 m，b 等于 d。必要条件准确分为

    m >= 822       or       m=0 and d >= 2058

所以 d 至多821足以保证正性。更宽的充分条件是 m 至多821且 d 至多2057。两种大规模修正尚未排除，无条件正下界仍未得到。本文也没有判断原图是否存在。

## 5　复核边界

Lean 复用第680篇的列表账目，从明确给定的分支前提出发检查合并、正性推论与等号约束。合订复现包进一步串联前篇的数值推理。由原图建立运输、谱秩和覆盖条件等环节仍需审读正文。附表只用本篇结论，特定区间可与第660篇取强者。

## 只给修正表数上限

按各支最不利的奇修正数分别计算，末列取较小者。仅使用本篇界。

        d  max m    binary     even   uniform
        0      0       116      417       116
        1      0       116      417       116
        2      2       114      416       114
        3      2       114      416       114
        4      4       112      416       112
        5      4       112      415       112
        6      6        28      415        28
        7      6        28      414        28
        8      8        28      414        28
       10     10        28      413        28
       12     12        27      412        27
       20     20        27      409        27
       50     50        26      397        26
      100    100        25      377        25
      200    200        21      337        21
      400    400        15      257        15
      600    600         8      177         8
      700    700         5      137         5
      720    720         4      129         4
      721    720         4      129         4
      722    722         4      128         4
      750    750         3      117         3
      800    800         1       97         1
      820    820         1       89         1
      821    820         1       89         1
      822    822         0       88         0
     1042   1042         0       68         0
     2057   2056         0        1         0
     2058   2058         0        0         0

## 全局线性界的等号候选

必要的整数分拆。没有据此断言图可实现。

       P    d = m      copies    total
       0      822           0      822
       1      792          30      822
       2      762          60      822
       3      732          90      822
       4      702         120      822
       5      672         150      822
       6      642         180      822
       7      612         210      822
       8      582         240      822
       9      552         270      822
      10      522         300      822
      11      492         330      822
      12      462         360      822
      13      432         390      822
      14      402         420      822
      15      372         450      822
      16      342         480      822
      17      312         510      822
      18      282         540      822
      19      252         570      822
      20      222         600      822
      21      192         630      822
      22      162         660      822
      23      132         690      822
      24      102         720      822
      25       72         750      822
      26       42         780      822
      27       12         810      822

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P700.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S700
    structure Table where
      p : Nat
      delta : Int
      e : Nat
      ledger : (p:Int)+delta+e=1540
    def bad (x : Table) : Nat := if x.e=1540 then 0 else 1
    def paid (x : Table) : Nat := if x.delta=0 then 0 else 1
    def oddFix (x : Table) : Nat := if x.delta%2=0 then 0 else 1
    def oddE (x : Table) : Nat := x.e%2
    def loss (x : Table) := x.p+paid x-bad x
    theorem entry (x : Table) : bad x + loss x = x.p + paid x  /\ 
        oddE x <= bad x  /\  oddE x <= x.p + oddFix x  /\ 
        (oddE x=0  ->  2*bad x+oddFix x <= x.p+2*paid x) := by
      have e := x.ledger
      unfold loss oddE bad paid oddFix
      split <;> split <;> split <;> omega
    def tot (s : List Table) (f : Table  ->  Nat) := (s.map f).sum
    theorem aggregate (s : List Table) :
        tot s bad + tot s loss = tot s Table.p + tot s paid  /\ 
        tot s oddE <= tot s bad  /\ 
        tot s oddE <= tot s Table.p + tot s oddFix  /\ 
        (tot s oddE=0  ->  2*tot s bad+tot s oddFix <= tot s Table.p+2*tot s paid) 
        := by
      induction s with
      | nil => simp [tot]
      | cons x xs ih =>
        have h := entry x
        simp only [tot,List.map_cons,List.sum_cons] at ih |-
        omega
    def Outcome (P d m b B loss : Nat) : Prop :=
      b+loss=30*P+d  /\  822 <= b  /\  822+loss <= 30*P+d  /\ 
      (B=0  ->  2058 <= b  /\  4116+m <= 30*P+2*d  /\  2084 <= 5*P+2*d)  /\ 
      (0 < B  ->  822 <= B  /\  822 <= 30*P+m  /\  (m <= 4  ->  116 <= P+m))
    theorem join (s : List Table) (P : Nat) (cp : tot s Table.p=30*P)
        (binary : 0 < tot s oddE  ->  822 <= tot s oddE)
        (spectral : tot s oddE=0  ->  2058 <= tot s bad  /\  2084 <= 5*P+2*tot s 
        paid)
        (quiet : 0 < tot s oddE  ->  tot s oddFix <= 4  ->  116 <= P+tot s oddFix) 
        :
        Outcome P (tot s paid) (tot s oddFix) (tot s bad) (tot s oddE) (tot s loss)
         := by
      have h := aggregate s
      unfold Outcome
      omega
    theorem consequences (P d m b B l : Nat) (res : Outcome P d m b B l) :
        (m=0  ->  d=0  ->  116 <= P)  /\ 
        (m <= 821  ->  d <= 2057  ->  0 < P)  /\ 
        (P=0  ->  822 <= m  \/  2058 <= d)  /\ 
        (m=0  ->  2084 <= 5*P+2*d  \/  116 <= P) := by
      unfold Outcome at res
      omega
    theorem frontier (P d m b B l : Nat) (res : Outcome P d m b B l)
        (small : 30*P+d=822) 
        (nested : m <= d) (raw : B <= b  /\  B <= 30*P+m) :
        B=822  /\  b=822  /\  l=0  /\  m=d  /\  P <= 27  /\  12 <= m := by
      unfold Outcome at res
      omega
    #print axioms entry
    #print axioms aggregate
    #print axioms join
    #print axioms consequences
    #print axioms frontier
    end S700

