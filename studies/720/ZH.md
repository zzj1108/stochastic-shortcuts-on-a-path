# 正奇表数的872界及非零方向分支

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在假设的57度直径二摩尔图上，若偶运输数为奇数的表非空，则至少有872张。该结论不要求交换修正为零，也不要求事先知道方向图是否为空。

## II　奇表的自适应覆盖

反设奇表总数 B 为正且至多870。第660篇用奇修正证明的非零割费用同样适用于奇表，因为在邻域内两图相差若干个偶度三角形。因此 D 对称。以下两次压缩分别处理 H 和 D。

## 先按端点，再按方向

第711至716篇以支撑外闭邻域为额外费用，排除两端度均至多28的边。由于奇表图 H 为偶度图，度至少30的点覆盖所有奇表。第717篇将其中一个极小覆盖压到29点以下或恰为29。

第718、719篇证明覆盖外若有方向边，则方向总度必须同时满足互相冲突的上下限。于是同一覆盖兼顾 H 与 D。第665篇的恢复与读回定理迫使 H 为空，违反假设。第651篇的偶性再排除871。

## 副本推论

若 P 计诱导彼得森副本，m 计奇修正位置，每个奇表需要奇副本重数或奇修正。各副本含三十对非邻点，因此

    B > 0  ==>  30P+m >= B >= 872

即使没有副本，这一结论仍容许 m 很大。它只提高了零副本所付出的代价。

## 核验范围

Lean 组合轻边、重覆盖及外部方向的排除接口。主包还将这些接口与前篇的数值推导连接。

遍历旧界刚开始允许的全部偶数，展示新界对副本数线性估计的影响。

## 与旧门槛比较

遍历旧界刚开始允许的全部偶数，展示新界对副本数线性估计的影响。

       B    old permits   new permits   ceil(B/30)
     822              1             0           28
     824              1             0           28
     826              1             0           28
     828              1             0           28
     830              1             0           28
     832              1             0           28
     834              1             0           28
     836              1             0           28
     838              1             0           28
     840              1             0           28
     842              1             0           29
     844              1             0           29
     846              1             0           29
     848              1             0           29
     850              1             0           29
     852              1             0           29
     854              1             0           29
     856              1             0           29
     858              1             0           29
     860              1             0           29
     862              1             0           29
     864              1             0           29
     866              1             0           29
     868              1             0           29
     870              1             0           29
     872              1             1           30
     874              1             1           30

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P720.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S720
    theorem minimumCost (B k K q d : Nat) (r : k <= 28)
        (a : 2*q <= K) (b : d <= q)
        (p : 1740+K+(30-q)*(k-d) <= 2*B+2*k) :
        870 <= B  /\  (B=870  ->  q=k  /\  d=k  /\  K=2*q) := by
      by_cases h : q <= 27
      * have t := Nat.mul_le_mul_right (k-d) (show 3 <= 30-q by omega)
        omega
      by_cases u : q=28
      * rw [u] at p; omega
      * omega
    def need (g d : Nat) := (g-1)*(g-d)+(1+d^2)*d
    theorem grid : forall  w d : Fin 30, 0 < d.val  ->  d.val < w.val  -> 
        let g := 58-w.val
        870 < need g d.val  \/  (g+2)*(870-w.val*g) < 2*need g d.val := by
      decide +kernel
    theorem vanish (w d R B : Nat) (size : w <= 29)
        (pos : 0 < d) (hi : d < w) (b : B <= 870)
        (cost : need (58-w) d <= R) (h : R <= B)
        (cap : 2*R <= (58-w+2)*(B-w*(58-w))) : False := by
      have x := grid <w,by omega> <d,by omega> pos hi
      dsimp only at x
      have a := Nat.mul_le_mul_left (58-w+2)
        (show B-w*(58-w) <= 870-w*(58-w) by omega)
      omega
    def EitherCase (B : Nat) : Prop :=
      (exists  k q d K : Nat, 0 < k  /\  k <= 28  /\  d <= q  /\  2*q <= K  /\ 
        (0 < d  ->  2*q+26 <= K)  /\  1740+K+(30-q)*(k-d) <= 2*B+2*k)  \/ 
      (exists  w j R : Nat, w <= 29  /\  0 < j  /\  j < w  /\  need (58-w) j <= R  
        /\ 
        R <= B  /\  2*R <= (58-w+2)*(B-w*(58-w)))
    theorem oddFloor (B : Nat) (p : 0 < B) (e : B%2=0)
        (split : 0 < B  ->  B <= 870  ->  EitherCase B) : 872 <= B := by
      by_cases h : B <= 870
      * rcases split p h with <k,q,d,K,i,j,l,m,o,z>|<w,j,R,a,b,c,t,u,v>
        * obtain <r,s> := minimumCost B k K q d j m l z
          have a := s (by omega)
          omega
        * exact (vanish w j R B a b c h t u v).elim
      * omega
    theorem rate (B P m : Nat) (b : 872 <= B) (c : B <= 30*P+m) :
        872 <= 30*P+m  /\  (m <= 1  ->  30 <= P) := by omega
    #print axioms minimumCost
    #print axioms grid
    #print axioms vanish
    #print axioms oddFloor
    #print axioms rate
    end S720

