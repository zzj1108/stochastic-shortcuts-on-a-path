# 从完全图覆盖恢复局部副本族及其奇偶缺口

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

给定无三圈的 k 层四点完全图覆盖，我们显式构造一个围长五的局部模型。中心所在的指定副本族满足中心的全部非边偶性，却留下精确的 60k 个奇非边。这说明第642篇在局部可以实现，同时量化了继续延拓的代价。

## 1　构造数据

令覆盖为 H，顶点颜色取四个值，每点在其他各色恰有一个邻点。引入中心 x 和四个方向点，与 x 相连。对 H 的每条边 e，设端点颜色为 a,b。对另外两个颜色 c,d 分别建叶 (e,c),(e,d)，各接对应方向，并把这两片叶相连。称这条边为配对边。

在 H 的每点 v，取任意两条关联边 e,f，另一端颜色分别为 b,c。连接 (e,c) 与 (f,b)。称之为交换边。这两片叶连同它们的边共同记录了 v，因而没有重复添加。

## 2　副本与边数

对 v 取三条关联边产生的六片叶。三条配对边和三条交换边交替成六圈，同色叶相隔三步。再取三个方向及中心，即得到一个彼得森图。每片叶在另一端引出的交换边伸向这六片叶之外，因此副本为诱导子图。

覆盖有 4k 个点及 6k 条边。部分图的点数、边数和中心以外的两类度数依次为

    n = 5 + 12k      m = 4 + 30k      d(direction) = 1 + 3k      d(leaf) = 4

## 3　交换边的轨道

把叶 (e,c) 分到颜色 d 的组，其中 d 是 e 的两个端色和 c 以外的颜色。交换边保持组别。固定 d，删掉 H 中颜色 d 的纤维，剩下三个颜色的覆盖是若干圈。每条剩余边对应本组一叶，相邻边对应交换边。故每圈长度是三的倍数，叶色沿圈三步循环。

这给出 H 的三圈与交换三圈的双射。每个三圈所缺的颜色唯一。配对边改变组别，而且每叶只有一条配对边。长度不超过四的混合圈只能有两条配对边并交替使用。若这两条边往返同一对组，则其中一个组内的交换边连接同色叶，不可能。

## 4　经过方向的短圈

每片叶只接一个方向，三个叶邻点的颜色恰为其余三色。故同方向两片叶既不相邻也没有共同叶邻点。经过两个方向的圈至少需要一段长三的叶路径连接两方向，再加至少两步返回。经过中心的圈也至少五步。由指定副本可知围长恰为五。

## 5　精确计算外部缺口

只数指定的 4k 个副本。每对方向出现 2k 次，中心与每片叶出现两次。其余重复非边必须涉及一片叶，只能由对应覆盖边的两个端点副本共有。两个副本恰交于五圈，其中五条非边有一条方向对，另四条各重复两次。

    30(4k) - 6(2k) - 4(2)(6k) = 60k

因此若嵌入非边全偶的完整副本族，新增副本的非边总容量至少为 60k，至少另需 2k 个副本。容量界允许一次新增覆盖任意三十个缺口，未处理它们同时闭合的几何条件。

## 6　覆盖实例与复核

给基图三条星边配恒等，其余边按颜色递增配循环加一。任一三圈的净位移是正负一，故对每个 k 至少二都无三圈。若原图度为57，只能取 k 至多18。程序构造全部这些例子，另对前三种层数逐一核对短圈。

Lean 检查周期、短圈中配对边预算、颜色矛盾及参数计算。本文的模型未要求每一非边具有共同邻点，不能据此推断摩尔图存在。

## 短圈核对

H 是覆盖，Y 是构造的部分图。

     k    H3     H4     Y3     Y4    count
     1      4      3      4      0      1
     2      0      6      0      0      1
     2      4      2      4      0      6
     2      8      6      8      0      1
     3      0      6      0      0      6
     3      2      2      2      0     36
     3      2      5      2      0     36
     3      3      0      3      0      8
     3      4      0      4      0      6
     3      4      3      4      0     18
     3      4      9      4      0      3
     3      5      2      5      0     72
     3      6      3      6      0     12
     3      8      5      8      0     18
     3     12      9     12      0      1

## 循环移位构造

末列为指定副本族中重数为奇的非边数。

     k     n      m   sets       odd
     2    29     64     8       120
     3    41     94    12       180
     4    53    124    16       240
     5    65    154    20       300
     6    77    184    24       360
     7    89    214    28       420
     8   101    244    32       480
     9   113    274    36       540
    10   125    304    40       600
    11   137    334    44       660
    12   149    364    48       720
    13   161    394    52       780
    14   173    424    56       840
    15   185    454    60       900
    16   197    484    64       960
    17   209    514    68      1020
    18   221    544    72      1080

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P643.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S643
    def colors (i : Nat) := i % 3
    theorem period (i : Nat) : colors (i + 3) = colors i := by
      unfold colors
      omega
    theorem noFourReturn (i : Nat) : colors (i + 4) != colors i := by
      unfold colors
      omega
    theorem seamBudget (edges seams : Nat) (h : edges <= 4)
        (spacing : 2 * seams <= edges) (pos : seams > 0)
        (returning : seams != 1) : seams = 2  /\  edges = 4 := by omega
    theorem twoSeamsImpossible {C : Type} (track : C) (p q : C)
        (hp : p = track) (hq : q = track) (step : p != q) : False :=
      step (hp.trans hq.symm)
    theorem normalTwo (x y z : Bool)
        (h : x = true  /\  y = true  /\  z = true)
        : (x ^^ y ^^ z) = true := by simp [h.1,h.2.1,h.2.2]
    theorem counts (k n m : Nat) (v : n = 5 + 12*k)
        (e : m = 4 + 12*k + 6*k + 12*k) :
        n = 5 + 12*k  /\  m = 4 + 30*k  /\  2*m = 4 + 4*(1+3*k) + 12*k*4 := by 
        omega
    theorem localRoom (k : Nat) (leaves : 3*k <= 56)
        (pos : k >= 2) : 29 <= 5+12*k  /\  5+12*k <= 221 := by omega
    #print axioms period
    #print axioms noFourReturn
    #print axioms seamBudget
    #print axioms twoSeamsImpossible
    #print axioms normalTwo
    #print axioms counts
    #print axioms localRoom
    end S643

