# 从独占邻点恢复覆盖上的有向矩阵

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

设奇表图与方向图有一个大小不超过57的共同顶点覆盖。在二元域中，我们从覆盖外的矩阵恒等式恢复一个唯一的有向方阵。它的对称化恰为内部方向图。恢复式将覆盖外任意一行表示成若干标准行的异或，允许逐位置核对。

## 1　矩阵的尺寸

设 A 为原图邻接矩阵，H 为奇表矩阵，D 为方向矩阵。假定 D 对称并满足第655篇的恒等式。设 W 为共同覆盖，L 为其补。按 W、L 顺序写分块，分号位置用换行说明。

    B=A[L,W]      K=I+A[L,L]      T=H[L,W]      E=D[L,W]      J=D[W,W]

由于覆盖条件，H 与 D 的 L 主块都为零。B、T、E 具有相同的长方形尺寸。用 X 表示修正后的跨块，定义如下。

    X = T + K E

## 2　双边方程的外部压缩

取 H 加 AH 加 HA 在 L 上的主块，恰为 B 乘 T 的转置加其转置。对右侧的两次 I 加 A 乘法保留所有经过 W 的项。

    B T^t + T B^t = B J B^t + B E^t K + K E B^t
    B X^t + X B^t = B J B^t

这里使用 K 对称。若仅知 H 被覆盖，最右侧还会有 K 乘 D 的外部主块再乘 K。第662篇的共同覆盖正好消去这项。

## 3　独占邻点的存在

称 L 中只邻接一个 W 点 i 的点为 i 的独占邻点。任何不同于 i 的 W 成员至多消去 i 的一个候选。若与 i 相邻则消去自身，若不邻则消去唯一共同邻点。因此每个 i 至少有 58 减 w 个选择，其中 w 是覆盖大小。

各取一个记作 p(i)。相应 B 行为第 i 个单位行。取 X 的这些行作方阵 S。无须给原图顶点作额外一致排序，只要两次取块时使用同一组坐标。

## 4　恢复、唯一性与逆向

在第二节的方程中依次代入两个独占行，再代入任意行 y 与一个独占行，得到

    S(i,j)+S(j,i) = J(i,j)
    X(y,j) + sum_{k in N(y) cap W} S(j,k) = sum_{k in N(y) cap W} J(k,j)

代入第一式，同一项出现两次消去。所以 X 等于 BS。任取另一组独占邻点也读出相同的 S，因为每个独占行都读取同一标准行。逆向，将 X 等于 BS 代入，只要 S 加转置等于 J 就满足外部方程。

固定交替矩阵 J 时，S 的每个对角元可任选，每个无序异点对也有一个自由位。因此外部方程的解数为二的 w 乘 w 加一再除以二次方。完整图还须施加边支撑和方向定义，不能把这些自由位全部当成图的选择。

## 5　可复核的独占行证明

Lean 将每一行 B 写成标号列表，证明异或对列表求和可分配。由任意行与独占行的方程直接推出两个恢复结论，列表允许任意有限长度。独占邻点存在及矩阵分块来自正文。

程序对一至三列的模型直接枚举所有 X，比较两边方程并核验各个 J 上的纤维大小。增加全一行是为了检验多个标准行同时参与时是否正确抵消。

## 完整二元块检验

在单位行之外加入全一和全零行，枚举全部候选矩阵。

      w    wtX   wtD/2   count
      1      0      0       1
      1      2      0       1
      2      0      0       1
      2      2      0       2
      2      2      1       4
      2      4      0       5
      2      4      1       4
      3      0      0       1
      3      2      0       3
      3      2      1      12
      3      2      2       3
      3      4      0      15
      3      4      1      36
      3      4      2      48
      3      4      3      12
      3      6      0      26
      3      6      1      96
      3      6      2      90
      3      6      3      40
      3      8      0      15
      3      8      1      36
      3      8      2      48
      3      8      3      12
      3     10      0       3
      3     10      1      12
      3     10      2       3
      3     12      0       1

## 自由度与独占行

中间两列分别为交替块和每个纤维的二元维数。

      w    w^2      alt    fiber   private
      1      1        0        1        57
      2      4        1        3        56
      3      9        3        6        55
      4     16        6       10        54
      5     25       10       15        53
      6     36       15       21        52
      7     49       21       28        51
      8     64       28       36        50
      9     81       36       45        49
     10    100       45       55        48
     11    121       55       66        47
     12    144       66       78        46
     13    169       78       91        45
     14    196       91      105        44
     15    225      105      120        43
     16    256      120      136        42
     17    289      136      153        41
     18    324      153      171        40
     19    361      171      190        39

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P663.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S663
    def bitSum {I : Type} (is : List I) (f : I  ->  Bool) : Bool :=
      match is with
      | [] => false
      | i::t => f i ^^ bitSum t f
     
    theorem linear {I : Type} (is : List I) (f g : I  ->  Bool) :
        bitSum is (fun i => f i ^^ g i) = (bitSum is f ^^ bitSum is g) := by
      induction is with
      | nil => rfl
      | cons i t ih =>
        simp only [bitSum,ih]
        cases f i <;> cases g i <;> cases bitSum t f <;> cases bitSum t g <;> 
        decide
     
    theorem bitEq {I : Type} (is : List I) (f g : I  ->  Bool)
        (e : forall  i, f i = g i) : bitSum is f = bitSum is g := by rw [funext e]
     
    theorem recover {I L : Type} (cols : L  ->  List I)
        (p : I  ->  L) (X : L  ->  I  ->  Bool) (D : I  ->  I  ->  Bool)
        (privateRow : forall  j, cols (p j) = [j])
        (equation : forall  y j,
          (X y j ^^ bitSum (cols y) (X (p j))) =
            bitSum (cols y) (fun k => D k j)) :
        (forall  i j, D i j = (X (p i) j ^^ X (p j) i))  /\ 
        (forall  y j, X y j = bitSum (cols y) (fun k => X (p k) j)) := by
      have pair : forall  i j, D i j = (X (p i) j ^^ X (p j) i) := by
        intro i j
        have h := equation (p i) j
        rw [privateRow] at h
        simpa [bitSum] using h.symm
      refine <pair, ?_>
      intro y j
      have h := equation y j
      rw [bitEq _ _ _ (fun k => pair k j), linear] at h
      exact (show forall  a b c : Bool, (a ^^ c) = (b ^^ c)  ->  a = b from by 
        decide) _ _ _ h
     
    theorem expansion (a b c d e : Bool) :
        ((a ^^ b) ^^ (c ^^ d) ^^ e) =
        ((a ^^ c) ^^ (b ^^ d) ^^ e) := by
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
    theorem positions (w used : Nat) (a : used+1 <= w)
        (b : w <= 57) : 58-w <= 57-used := by omega
    #print axioms linear
    #print axioms bitEq
    #print axioms recover
    #print axioms expansion
    #print axioms positions
    end S663

