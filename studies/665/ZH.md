# 小共同覆盖的刚性与464张奇表门槛

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在假设的57度摩尔图中，奇表数 B 要么为零，要么至少464。我们先证明一个与边数无关的消失定理。若方向矩阵对称，且它与奇表图有大小至多29的共同顶点覆盖，则两图都空。

## 1　内部余项

令 A 为邻接矩阵，H 记录偶运输数模二，D 为 AH 在原图边上的限制。设 W 为题设覆盖。由第663、664篇，将恢复的 S 在覆盖外补零。它只用原图边且行列均偶，D 等于 S 加其转置。跨块 H 在外行内列等于 AS。在二元域令

    R = H + AS + S^t A + S + S^t

R 的两个跨块为零，外部主块也为零。记全一矩阵为 U。由摩尔参数及第639篇，有

    A^2=A+U       AHA=0       US=0       S^t U=0
    A R A = A^2 S A + A S^t A^2 + A S A + A S^t A = 0

后一个等式利用列和，不能单凭 S 支撑于覆盖内部得到。每个 i 在覆盖外任选一个独占邻点 p(i)。在 p(i)、p(j) 位置，上式左侧就只读到 R 的第 i,j 项。因此 R 恒零。

## 2　方向的两次读回

在原图边上，H 为零，而 AS 和其转置也为零，因为相邻两点没有共同邻点。故 S 必对称，进而 D 为零。剩下的关系是

    H=AS+SA       AH=AS+ASA

固定原图边 xy。乘积 ASA 在此处对所有首点邻接 x、末点邻接 y 的有向 S 边取和。若首点不是 y 且末点不是 x，就会有四圈，两个中间点重合也不可能。剩下的是从 y 发出和到 x 终止的两组边。

这两组的和分别为零，公共项 yx 在并集中只应计一次，故 ASA 在该边等于 S 的该项。因此由 AH 读出的 D 等于 S。与第一次 D 为零合并，得 S 及 H 全零。

## 3　无附加覆盖假设的结论

若奇表数正且至多462，第662篇由矩形乘积界和方向计费产生至多28点的共同覆盖，且保证 D 对称。前两节给出矛盾。第651篇证明 B 为偶，故下一可能数为464。

这一结论控制奇偶偏离。若所有表都偶，二元方法允许零矩阵，仍须研究数值偏离。这里没有给出464取等构造。

## 4　核验范围

Lean 从支撑内的列表读数证明双边检测，并检查逐边合并与偶数进位。矩阵的来源和围长推理由正文承担。程序对三度与七度图的基本圈逐个构造 S，验证 AH 的边读回和双边消去。基本圈张成偶度子图空间，因此线性检验覆盖两实例的整个圈空间。

## 基本圈上的算子试验

取广度优先树的每条弦，检查双边消去和边上读回。

      d   cycle    wtH/2     count
      3       5       10         6
      7       5       50       126

## 从覆盖到检测

独占点下界减去伙伴池大小为正，最后一列是可能的无向位置数。

       w  private       pool     gap     pairs
       2       56          0      56         1
       3       55          1      54         3
       4       54          2      52         6
       5       53          3      50        10
       6       52          4      48        15
       7       51          5      46        21
       8       50          6      44        28
       9       49          7      42        36
      10       48          8      40        45
      11       47          9      38        55
      12       46         10      36        66
      13       45         11      34        78
      14       44         12      32        91
      15       43         13      30       105
      16       42         14      28       120
      17       41         15      26       136
      18       40         16      24       153
      19       39         17      22       171
      20       38         18      20       190
      21       37         19      18       210
      22       36         20      16       231
      23       35         21      14       253
      24       34         22      12       276
      25       33         23      10       300
      26       32         24       8       325
      27       31         25       6       351
      28       30         26       4       378
      29       29         27       2       406

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P665.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S665
    theorem remove (a b c d : Bool) :
        (((a ^^ b) ^^ (c ^^ d)) ^^ (a ^^ c) ^^ (b ^^ d)) = false := by
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    def dot {I : Type} (xs : List I) (f : I  ->  Bool) : Bool :=
      match xs with
      | [] => false
      | i :: t => f i ^^ dot t f
    theorem detect {I V : Type} (rows : V  ->  List I) (p : I  ->  V)
        (R : I  ->  I  ->  Bool) (h : forall  i, rows (p i) = [i])
        (kill : forall  x y, dot (rows x) (fun i => dot (rows y) (R i)) = false) :
        forall  i j, R i j = false := by
      intro i j
      have e := kill (p i) (p j)
      simpa [h,dot] using e
     
    theorem edge (s t d left right : Bool)
        (r : (s ^^ t) = false) (split : d = (s ^^ t))
        (geom : d = (left ^^ right ^^ s))
        (a : left = false) (b : right = false) : s = false  /\  d = false := by
      rw [r] at split
      rw [a,b,split] at geom
      exact <by simpa using geom.symm, split>
     
    theorem gap (B : Nat) (ev : B%2=0)
        (sparse : 0 < B  ->  B <= 462  ->  exists  s : Bool, s = true  /\  s = 
        false) :
        B = 0  \/  464 <= B := by
      by_cases b : 0 < B  /\  B <= 462
      * obtain <s,x,y> := sparse b.1 b.2
        simp [x] at y
      * omega
    #print axioms remove
    #print axioms detect
    #print axioms edge
    #print axioms gap
    end S665

