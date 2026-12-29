# 全偶运输迫使每条边的比值被四整除

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在假设的57度摩尔图中，若每张分离运输表的偶置换数为偶，则由匹配恢复的实赋号矩阵在每一条边上的四次余项都被四整除。该结论同时适用于对称和反对称赋号，且无须限制偏离1540的表数。

## 1　先从非边取得同余

设原图是参数为 (3250,57,0,1) 的简单图。对非边 xy，以 e 计3080个分离选择中的偶运输数。第638篇前三节由全偶条件恢复有向赋号邻接矩阵 G，转置为 eps 倍 G，其中 eps 为正一或负一。按第666篇取

    M=eps G^2-57I       Q=M^2-55M-3192I=G^4-169 eps G^2+3192I

Q 对称、对角为零且与 G 交换。非边上 Q 的对应项等于二倍 e 与1540之差乘 M 的匹配符号，即

    Q(x,y)=2(e(x,y)-1540)M(x,y)

于是在模四计算中，Q 只剩原图边位置。这里没有用到偏差的大小或符号。

## 2　沿折角传递

在有向边上写 h(x,y) 为 Q(x,y) 除以 G(x,y)。由于原图无三角形和四圈，长度四的连接走法与经过该边的五圈对应。两端各取一个其他邻点，靠唯一共同邻点闭合，故有3136项。每项为正负一，因而比值是偶整数。

任取二步路 x,y,z，两端不邻接。交换式在这对端点处模四只剩一个共同邻点。

    G(x,y)G(y,z) (h(x,y)-h(y,z)) = 0   mod 4

两因子均为单位。反向时比值至多反号，偶整数取负模四不变。因此同一顶点发出的57个比值具有共同余数。

## 3　顶点处消去余数二

对称时，一个负五圈在固定顶点的两条边上各贡献一次负号。设经过该点的负五圈有 a 个。将全部正号作为基准，翻转一次贡献减少二，因此该点的比值总和为

    57(3136)-4a

反对称时，沿同一个五圈反向会翻转五个边号。两条出边贡献是相反数，总和恰为零。也可用 G 的五次幂反对称来检验。故无论哪种情形，比值总和都被四整除。57与四互素，共同余数只能为零。

## 4　与稀疏假设的关系

第673篇在偏差支撑较小时排除了连通核上的余数二。这里在整个图上排除，之后可先选择边比值再估计支撑。不能由此推断所有比值在整数上相同。

Lean 验证单位消去、反号、列表求和及奇度结论。程序在三度图上分别切换六条边的符号，直接乘矩阵检验。五圈对应与赋号恢复由正文及所引前篇承担。

## 三度图上的两种赋号

改变六条边的符号。异项数按模四非零计，三度模型的二次系数取七。

      eps   nonedge      edge    tests
        1       14         8       60
        1       30         0        4
       -1       10        10       24
       -1       18         6       40

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P681.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S681
    theorem cancelUnit (x y a b : Int)
        (hx : x=1  \/  x= -1) (hy : y=1  \/  y= -1)
        (h : (x*y*a-x*y*b)%4=0) : a%4=b%4 := by
      rcases hx with h1|h1 <;> rcases hy with h2|h2 <;>
        simp [h1,h2] at h <;> omega
    theorem step (x y : Int) (h : (x-y)%4=0) : x%4=y%4 := by omega
    theorem path (xs : List Int) (a : Int)
        (h : forall  u  in  xs, u%4=a%4) : xs.sum%4=((xs.length:Int)*a)%4 := by
      induction xs with
      | nil => simp
      | cons x t ih =>
        have l := h x (by simp)
        have b := ih (fun y k => h y (by simp [k]))
        simp only [List.sum_cons,List.length_cons,Int.natCast_add,
          Int.natCast_one,Int.add_mul,Int.one_mul]
        omega
    theorem oddDegree (xs : List Int) (a : Int)
        (h : forall  u  in  xs, u%4=a%4) (s : xs.sum%4=0)
        (d : xs.length=57) : a%4=0 := by
      have e := path xs a h
      rw [d] at e
      norm_cast at e
      omega
    theorem symCount (a t : Int) (s : a=57*3136-4*t) : a%4=0 := by omega
    theorem skewReverse (x : Int) (h : x%2=0) : (-x)%4=x%4 := by omega
    #print axioms cancelUnit
    #print axioms step
    #print axioms path
    #print axioms oddDegree
    #print axioms symCount
    #print axioms skewReverse
    end S681

