# 任意实偏差的角图守恒与端点预算

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

设全部非边的偶运输数 e 都为偶。对任意固定实数基准 c，若有 b 张表偏离 c，其端点至多有 b 个。我们给出损失的逐中心分解，说明哪些局部形状才能使端点数接近异常对数。

## 1　从运输到实矩阵

取参数为 (3250,57,0,1) 的图。第638篇前三节从所有 e 为偶得到实赋号邻接矩阵 G，其转置等于自身或其相反数。令 M 为 G 转置乘 G 再减57倍单位阵。它只支撑在非边上，取值为匹配的符号。

    f(xz)=e(xz)-c      Q=M^2-(2c-3025)M-3192I

M 平方在非边乘回 M 的相应符号，得到55个正的共心项加3080个分离项的符号和。故 Q 在非边等于两倍 f 乘 M 的相应项。对角为零，且 Q 与 G 交换，因为 M 是 G 的多项式。

## 2　双向相同的流

在一条原图边 xy 比较 QG 与 GQ。因无三角形，其余求和项只涉及非边。在 QG 中若 z 邻接 y，则 M 的 xz 项为 G(yx)G(yz)。再乘 G(zy)，反向符号两次相消，留下 G(xy)。另一侧同理，得到

    F(x,y)=sum_{z in N(y) minus x} f(xz)=F(y,x)

由唯一中心，每个异常对恰在一个邻域形成一条加权边。中心 y 的角图中，顶点 x 的加权度即 F(x,y)。负权允许抵消；只有一条非零边的顶点绝不可能抵消。

## 3　局部与整体的损失

对中心 y 记边数为 t，非零加权度的点数为 l，另有 n 个非孤立点加权度为零。后者普通度至少二。于是

    2t >= l+2n      t >= n + 1_{l>0} + floor(max(l-1,0)/2)

令 S 为异常端点集。若某端点参与非零流，借对称性它本身作为中心也有非零流，可向该中心的指示项计费。其他端点在至少一个角图中有零和关联，向其中一次计费。两种资源不重叠。求和得到

    card(S) + sum_y floor(max(l_y-1,0)/2) <= b

更精确地，差额由未用的零和关联以及逐中心第二个不等式的余量组成。若端点数等于 b，则每个中心至多有两个非零流。任一不参与流的活动点只能在一个角图中活动，参与流的点不能再有零和关联。

## 4　使用范围与核验

基准1540是后续使用的情形，证明未用 f 同号，也未限制修正表数量。Lean 证明局部余量、有限求和与取等计费。程序枚举至多五点的全部正负单位权角图，以覆盖可抵消和不可抵消两类输入。

## 带符号的角图

边权取正负一，去掉所有含孤点的情形。最小余量按非零流数分组。

       v   l   n   min  at min     total
       2   2   0     0        2         2
       3   1   2     0        6         6
       3   2   1     0        6         6
       3   3   0     1        6         8
       4   0   4     0        6         6
       4   2   2     0       24       156
       4   3   1     1       48       240
       4   4   0     1       12       234
       5   0   5     1       30        42
       5   1   4     0      120       420
       5   2   3     0      120      4020
       5   3   2     1      480     13140
       5   4   1     1      120     22320
       5   5   0     2      120     15706

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P666.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S666
    def cost (l n : Nat) := n + if l = 0 then 0 else 1
    theorem angle (l n e : Nat)
        (hand : l+2*n <= 2*e) : cost l n <= e := by
      unfold cost
      split <;> omega
    theorem surcharge (l n e : Nat) (hand : l+2*n <= 2*e) :
        cost l n + (l-1)/2 <= e := by
      unfold cost
      split <;> omega
    theorem sumBudget (a : List (Nat  x  Nat  x  Nat))
        (h : forall  x  in  a, x.1 + 2*x.2.1 <= 2*x.2.2) :
        (a.map (fun x => cost x.1 x.2.1 + (x.1-1)/2)).sum <=
        (a.map (fun x => x.2.2)).sum := by
      induction a with
      | nil => simp
      | cons x xs ih =>
        have e := surcharge _ _ _ (h x (by simp))
        have t := ih fun y hy => h y (by simp [hy])
        simp only [List.map_cons,List.sum_cons]
        omega
    theorem incidence (s centers zeros extra b : Nat)
        (cover : s <= centers+zeros)
        (budget : centers+zeros+extra <= b) : s+extra <= b := by omega
    theorem tight (s centers zeros extra b : Nat)
        (cover : s <= centers+zeros)
        (budget : centers+zeros+extra <= b) (equal : b=s) :
        extra=0  /\  centers+zeros=s := by omega
    #print axioms angle
    #print axioms surcharge
    #print axioms sumBudget
    #print axioms incidence
    #print axioms tight
    end S666

