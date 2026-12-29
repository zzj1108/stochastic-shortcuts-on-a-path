# 彼得森计数与交换修正的722界及两分支定理

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在假设的57度直径二摩尔图中，至少722张分离表的偶运输计数偏离1540。若 P 计诱导彼得森副本，d 计交换修正非零的表，则三十倍 P 加 d 至少722。我们同时保留奇修正数和重复计数的损失，给出零副本情形的必要条件。

## 1　四个不同的计数

每条无序非边对应一张表。记 e 为3080个分离选择中的偶置换数，T 为这些运输的二循环总数，p 为同时含两端的副本数。副本按顶点集只计一次。令修正 delta 为 T 减 e。第443篇和修订第621篇给出

    p+delta+e=1540       sum p=30P

分别用 b、B、d、m 表示偏离1540、e 为奇数、修正非零、修正为奇数的表数。B 至多 b，m 至多 d。修正允许负值，一次置换也可以含多个二循环。

## 2　两条独立路线

若 B 正，第675至678篇的删除与共同覆盖论证给出 B 至少722。每个奇位都要求 p 为奇或修正为奇，因此

    722 <= B <= 30P+m

若 B 为零，第674篇由谱秩和连通核给出 b 至少1066。每个未修正的异常位置消耗至少两份副本。每个奇修正位置即使没有偏离1540，也必须消耗至少一份，因为 p 与修正同奇偶。结合第679篇的交集闭包得

    2132+m <= 30P+2d       3220 <= 10P+8d

这两式只在全偶分支同时主张。不能把其中较大的副本下界直接套用到有奇表的情形。

## 3　合并时保留重复和抵消

定义每张表的损失为 p 加修正非零的指示量，再减偏离1540的指示量。若二者均未贡献，由第一节必无偏离，故逐项损失非负。记总损失为 L。

    722 <= b = 30P+d-L       30P+d >= 722+L

例如一份副本与负一修正恰抵消时，本表损失为二。两份副本而无修正时损失为一。因此只看并集会丢失可用于提高副本保证的实际重数信息。

若三十倍 P 加 d 恰等于722，必有 B 与 b 均等于722且损失为零。每张异常表只可能有一份副本且无修正，或没有副本且修正为奇数。任何副本之间均不能共享非边。

## 4　对全局正性的准确含义

若 P 为零，则第一节使 B 等于 m，b 等于 d。因此或者至少722张修正为奇，或者修正全偶且至少1066张非零。特别是 d 至多721即可推出 P 正。若能同时证明 m 至多721和 d 至多1065，也足以推出正性。

目前两种大规模修正都没有被排除。本文没有无条件证明存在彼得森副本，也没有判定57度摩尔图是否存在。附表仅使用本批不等式，在小修正区间还应与第660篇已有结论取较强者。

## 5　形式化边界

Lean 对任意长度的表列表证明逐项与整体账目，再以副本双计数和两分支界为明确前提导出合并式。前文中的图论和谱论证明没有全部编码为从图公理出发的一条 Lean 定理。复现程序用含正负修正的有限范围交叉测试。

## 本批不等式单独给出的下界

按修正表数上限取奇修正数最大偶值，全偶列保守地不使用奇修正数。

        d  max m      odd     even   uniform
        0      0       25      322        25
        3      2       24      320        24
        4      4       24      319        24
        7      6       24      317        24
        9      8       24      315        24
       28     28       24      300        24
       36     36       23      294        23
       50     50       23      282        23
      100    100       21      242        21
      200    200       18      162        18
      300    300       15       82        15
      400    400       11       45        11
      500    500        8       38         8
      600    600        5       32         5
      700    700        1       25         1
      720    720        1       24         1
      721    720        1       23         1
      722    722        0       23         0
     1066   1066        0        0         0

## 单表账目的独立扫描

副本重数从零至249，修正从负1540至1540。Lean 中的逐表证明不受此截断。

      d    m    b    h   tight     cases
      0    0    0    0       1         1
      0    0    1    0       0       124
      0    0    1    1       0       124
      0    0    1    1       1         1
      1    0    0    0       0       124
      1    0    1    0       0    183086
      1    0    1    0       1      1540
      1    0    1    1       0    184625
      1    1    0    0       0       125
      1    1    1    0       0    184625
      1    1    1    1       0    183210
      1    1    1    1       1      1540

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P680.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S680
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
    theorem synthesis (s : List Table) (P : Nat)
        (copyCount : tot s Table.p=30*P)
        (binary : tot s oddE != 0  ->  722 <= tot s oddE)
        (spectral : tot s oddE = 0  ->  1066 <= tot s bad)
        (closure : tot s oddE = 0  ->  3220 <= 10*P+8*tot s paid) :
        722 <= tot s bad  /\  722+tot s loss <= 30*P+tot s paid  /\ 
        (722 <= 30*P+tot s oddFix  \/ 
          (2132+tot s oddFix <= 30*P+2*tot s paid  /\ 
            3220 <= 10*P+8*tot s paid)) := by
      have h := aggregate s
      by_cases a : tot s oddE=0
      * have b := spectral a
        have c := closure a
        omega
      * have b := binary a
        omega
    theorem zeroCase (P d m : Nat)
        (branch : 722 <= 30*P+m  \/  2132+m <= 30*P+2*d)
        (none : P=0) : 722 <= m  \/  1066 <= d := by omega
    #print axioms entry
    #print axioms aggregate
    #print axioms synthesis
    #print axioms zeroCase
    end S680

