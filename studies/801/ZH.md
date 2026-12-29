# 从逐表修正到分离三元组的边界

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

把奇修正图写成分离三元组的模二边界。对每一个点集的割，给出含抵消余量的局部公式，副本重数的影响可逐项扣除。

## I　单个彼得森副本的三元组表示

设 X 是参数为 (3250,57,0,1) 的假设简单图。分离三元组是两两不邻且没有共同邻点的三个点。给定一族这样的无序三元组，定义其边界为出现奇数次的无序点对集合。两个族作对称差，边界也作对称差。

沿用第800篇。对非边记 e 为偶运输数，T 为二循环总数，p 为经过两端的副本数。令 H、M、Z 分别记录 e、修正 T 减 e、p 的奇偶性。三点匹配复合的二循环数减偶性指示量为权 w。换起点和反向不改变权。令 U 为奇权三元组族，F 为其大小。

    p+T=1540       M=boundary(U)       H=M xor Z

固定一条非边，含它的各三元组的权之和就是该表的修正。取模二即得中式。对每个点，其邻接计数在每个三元组中增加零或二，故 M 中各度均偶。

## 割上的精确损失

任取点集 S。令 f 为 U 中同时接触两侧的三元组数。跨割对 i 在 U 内出现 n(i) 次。跨割奇修正数记 m，跨割奇表数记 b，跨割奇副本重数对数记 z。

    2f = m + 2 sum_i floor(n(i)/2)       b <= m+z

一个横跨三元组恰有两个跨割对。保留余量后，割上的重复不能用割内的三条边价格支付。由此随时可用二倍 F 加 z 控制 b，选择割也无需假设 U 已知。

## 核验范围

Lean 对任意次数列验证折叠及割公式的整数推论。匹配复合及副本计数沿用修订第621篇和第798篇。

在彼得森图上取所有分离三元组的一个确定子族，再在霍夫曼单例图上使用同一规则和单点割，核对每次余量。

## 小图上的全部割

在彼得森图上取所有分离三元组的一个确定子族，再在霍夫曼单例图上使用同一规则和单点割，核对每次余量。

     degree   triples     support    cuts     max loss    tight
          3        12          18    1024            9        2
          7      4190         492      50          260        0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P801.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S801
    def pairs (L : List Nat) := (L.map (fun n => n/2)).sum
    def bits (L : List Nat) := (L.map (fun n => n%2)).sum
    theorem splitCounts (L : List Nat) : L.sum=bits L+2*pairs L := by
      induction L with
      | nil => decide
      | cons n l ih =>
        simp only [bits,pairs,List.map_cons,List.sum_cons] at ih |-
        omega
    theorem cut (L : List Nat) (f F b z : Nat) (a : L.sum=2*f)
        (h : f <= F) (t : b <= bits L+z) :
        bits L%2=0  /\  b+2*pairs L <= 2*F+z := by
      have q := splitCounts L
      omega
    #print axioms splitCounts
    #print axioms cut
    end S801

