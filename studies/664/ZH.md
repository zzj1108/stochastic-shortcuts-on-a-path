# 从重复读数到原图边支撑

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

第663篇的恢复矩阵 S 先验允许任意方向。这里利用同一行在多处出现的事实，证明共同覆盖大小至多29时，S 只能使用原图边，且方向图的跨块全部消失。论证需要每个方向分别满足偶性。

## 1　方向与分组

在57度直径二摩尔图上，令 H 是偶运输数的奇偶矩阵，D 是 AH 在原图边上的限制。假设 D 对称，W 覆盖两图，大小 w 至多29。记 L 为补集。以下矩阵均在二元域计算。

    B=A[L,W]    E=D[L,W]    T=H[L,W]    X=T+E+A[L,L]E=BS

固定覆盖点 i。取只邻接 i 这一个覆盖点的外点 y。其 D 行只可能在 i 非零，但行重为偶，故全零。D 的对称性给出每个邻点 a 都满足下式。

    sum_{k in N(a) cap W} T(y,k) = D(a,y) = 0

在 W 去掉 i 后，按到 y 的唯一中间点分组。T 的这一行在每组取偶数个位置。乘积项中每个外邻点 a 只在自己的组有贡献，且 E 的该行也为偶，因为 D 没有 L 内边。没有一项能用 i，否则形成三角形。

## 2　同一坐标需要多少伙伴

由恢复，X 的 y 行恒等于 S 的 i 行。因此 S 对角为零且每行偶。假设该行选中一个与 i 不邻接的 j。对每个上述 y，唯一共同邻点 a 连接 y 与 j，并且 a 不等于 i。该组内还须选中另一个 k。

不同 y 不能共用 k。首先 j 与 k 决定唯一的 a。其次 i 与 a 通过 y 相接，也就决定唯一的 y。于是从独占邻点到剩余覆盖点存在单射。

    58-w <= number of private neighbors <= w-2

这要求 w 至少30。因而在本题范围内 S 仅支撑于原图边。等号门槛处，本论证只能给出伙伴耗尽的必要条件。

## 3　跨块回代

若 x 属于 L 且与 i 相邻，则 T 的相应项为零，BS 与 A 的外块乘 E 也都为零，因为非零贡献会给出从 x 到 i 的二步路。恢复方程给出 E 的相应项为零。E 在原图非边上本来就为零。

    E=0       T=BS       D[W,W]=S+S^t

最后一式和 D 的偶行给出 S 的列也为偶。这个列条件在再次左右乘 A 时会消去全一矩阵的贡献。

## 4　证明核验

Lean 用列表删除证明单射容量界，并将两次唯一性合成为不可重复选择。分组偶性与无三角形的使用在正文。程序在三度和七度实例固定根枚举覆盖，包括临界等号规模，独立检查伙伴不重用。

## 固定根的完整覆盖枚举

固定根零，逐一改变覆盖与指定非邻点。命中数按其他伙伴计。

      d    w      Y   hits      cases
      3    2      2      0          6
      3    3      1      0         24
      3    3      1      1         12
      3    3      2      0         12
      7    2      6      0         42
      7    3      5      0        504
      7    3      5      1       1260
      7    3      6      0        252
      7    4      4      0       5670
      7    4      4      1      15120
      7    4      4      2      10080
      7    4      5      0       3276
      7    4      5      1      10080
      7    4      5      2       2520
      7    4      6      0        630
      7    5      3      0      53760
      7    5      3      1     120960
      7    5      3      2      90720
      7    5      3      3      22680
      7    5      4      0      45360
      7    5      4      1     151200
      7    5      4      2     143640
      7    5      4      3      30240
      7    5      5      0       9072
      7    5      5      1      35280
      7    5      5      2      20160
      7    5      5      3       2520
      7    5      6      0        840

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P664.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S664
    theorem packing (ys : List Nat) (f : Nat  ->  Nat) (pool : List Nat)
        (nd : ys.Nodup) (mem : forall  y  in  ys, f y  in  pool)
        (unique : forall  y  in  ys, forall  z  in  ys, f y = f z  ->  y = z) :
        ys.length <= pool.length := by
      induction ys generalizing pool with
      | nil => simp
      | cons x t ih =>
        obtain <hx,ht> := List.nodup_cons.mp nd
        have m := mem x (by simp)
        have sm : forall  y  in  t, f y  in  pool.erase (f x) := by
          intro y hy
          have hy' : y  in  x::t := by simp [hy]
          have ne : f y != f x := by
            intro a
            have e := unique y hy' x (by simp) a
            exact hx (e \u25b8 hy)
          exact (List.mem_erase_of_ne ne).mpr (mem y hy')
        have l := ih _ ht sm (fun y a z b => unique y (by simp [a]) z (by simp 
        [b]))
        rw [List.length_erase_of_mem m] at l
        have pos : 0 < pool.length := List.length_pos_of_mem m
        simp only [List.length_cons]
        omega
     
    theorem obstruction (ys pool : List Nat) (w : Nat) (f a : Nat  ->  Nat)
        (nd : ys.Nodup) (mem : forall  y  in  ys, f y  in  pool)
        (u : forall  y  in  ys, forall  z  in  ys, f y = f z  ->  a y = a z)
        (v : forall  y  in  ys, forall  z  in  ys, a y = a z  ->  y = z)
        (large : 58 <= ys.length+w) (small : pool.length+2 <= w)
        (cap : w <= 29) : False := by
      have e := packing ys f pool nd mem (fun y h z k t => v y h z k (u y h z k t))
      omega
     
    theorem cross (t e a b : Bool) (eq : (t ^^ e ^^ a) = b)
        (h : t = false) (k : a = false) (l : b = false) : e = false := by
      simpa [h,k,l] using eq
    #print axioms packing
    #print axioms obstruction
    #print axioms cross
    end S664

