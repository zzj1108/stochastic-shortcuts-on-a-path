# 任意中点的参考路与异常伙伴的局部价格

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

我们把第672篇在连通好点核内部使用的参考路移至任意顶点。即使中点本身有偏离表，也能借它的好邻点控制一条入边。这让一条异常非边的两端都能独立施加约束。

## 1　中点不必是好点

全偶分支中令 S 为 e 偏离1540的表的端点，E 为其补集。记 r(v) 为 v 的异常伙伴数，q(v) 为邻接 S 的原图度，c(v) 为57减 q(v)。取第681篇的 Q 和 G，在原图边上写 h 为相应比值。

对 w 的两个不同好邻点 z 和 z'，在二者之间比较 QG 和 GQ，非边误差全消失。对称时 w 发往这些点的比值相同。反对称时任意两个出边比值互为相反数，所以若至少有三个好邻点就全零。记这个局部公共值为 h_w。

## 2　一条入边的参照

取 v 属于 S，邻接 w，且 c(w) 至少三并大于 r(v)。每名异常伙伴 u 不能等于 w，至多与 w 有一个共同邻点。因此存在好邻点 z 不邻接 v 的任何伙伴。v 不等于 z，二者由 w 连接，故不相邻。

    Q(v,w)G(w,z)=G(v,w)Q(w,z)        h(v,w)=h_w

现在可以换用 w 的任意好邻点 z。两侧的主项已相等，故所有来自 v 的异常伙伴的贡献之和必须为零。这一步只需其中任一项非零时至少还存在一项，允许实数符号任意。

## 3　过固定异常对的全部方向

固定异常对 vu，从 u 的好邻点中删去它与 v 的中心，至少剩56减 q(u) 个点。对每个剩余 z 记 w 为 v 与 z 的共同邻点。不同 z 给出不同 w，否则 u 与 w 有两个共同邻点。这里 w 不等于 u，因为 v 与 u 不邻接。

令 C 包含所有 c 至多 k 的点，其中 k 至少二且 r(v) 至多 k。落入 C 的方向至多为 v 邻接 C 的度数 a(v)。其余方向可用第二节，每个都需要 u 以外的另一伙伴。不同 z 无法共用该伙伴，因为它与 u 至多有一个共同邻点。得到

    q(u)+r(v)+a(v) >= 57

## 4　核验边界

Lean 证明列表单射、参考位置存在所需的反证、符号消去和最后计数。程序遍历三度与七度实例上的所有有序非边及额外伙伴。图到交换式的对应仍是正文论证。

## 第二伙伴的阻塞能力

遍历两张小图中的有序非边和其他远点，直接核对方向不重复。

       d    blocked        cases
       3         1          120
       3         0          180
       7         0        23100
       7         1        63000

## 可用参考点门槛

最后两列是零个或一个失效方向时伙伴的必要内部度。

       r   minGood    no losses    one loss
       1         3           56          55
       2         3           55          54
       3         4           54          53
       4         5           53          52
       5         6           52          51
       6         7           51          50
       7         8           50          49
       8         9           49          48
       9        10           48          47
      10        11           47          46
      11        12           46          45
      12        13           45          44
      13        14           44          43
      14        15           43          42
      15        16           42          41
      16        17           41          40
      17        18           40          39
      18        19           39          38

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P684.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S684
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
     
    theorem reference (zs pool : List Nat) (block : Nat  ->  Nat)
        (nd : zs.Nodup) (large : pool.length < zs.length)
        (unique : forall  y  in  zs, forall  z  in  zs, block y = block z  ->  y=z)
         :
        not  (forall  z  in  zs, block z  in  pool) := by
      intro h
      have e := packing zs block pool nd h unique
      omega
    theorem cancel (a b c : Int) (unit : c=1  \/  c= -1)
        (law : a*c=b*c) : a=b := by
      rcases unit with h|h <;> simp [h] at law <;> omega
    theorem three (a b c : Int)
        (x : a= -b) (y : a= -c) (z : b= -c) : a=0  /\  b=0  /\  c=0 := by omega
    theorem forced (r q hit lost : Nat)
        (p : 0 < r) (s : 57 <= q+1+hit+lost)
        (m : hit <= r-1) : 57 <= q+r+lost := by omega
    #print axioms packing
    #print axioms reference
    #print axioms cancel
    #print axioms three
    #print axioms forced
    end S684

