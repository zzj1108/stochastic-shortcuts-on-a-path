# 交换矩阵在连通核上的传播与边界秩压缩

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在全偶分支中，偏差矩阵可在连通好点集上减去一个固定的赋号邻接倍数。我们证明剩余的每个非零边界行必须消耗至少等于核内最小度的异常伙伴。把支撑大小和这份额外消耗分开计数，可以直接限制矩阵秩。

## 1　好点与公共比值

按第666篇取基准1540，Q 与赋号邻接 G 交换，Q 对称且对角为零。异常对数为 b，其端点集 S 大小为 s。取不交于 S 的连通诱导子图 E，最小度 k 至少三。令 T 为其补，大小 t。

在边上记比值为 Q 的项除以 G 的项。若二步路两端在 E 内，则交换式只剩唯一共同邻点的贡献，故沿路两个有向比值相等。

对称时反向保值，由连通性得到公共整数 h。反对称时任一点发往三个内部邻点的比值两两相反，只能均为零，此时取 h 为零。故 R 对称，与 G 交换，且 E 主块为零。

    R=Q-hG

## 2　每个内部邻点需要一个不同的伙伴

取 v 属于 T，w 属于 E，且 R(v,w) 非零。因 w 不接异常非边，vw 必为原图边。任取 w 在 E 内的邻点 z。对 v,z 比较 RG 与 GR，后者为零，因为 z 的 R 列只可能使用原图邻点，而唯一共同邻点 w 在 E 内。

    sum_{u in N(z) minus w} R(v,u)G(u,z) = -R(v,w)G(w,z)

右侧非零，故存在 u 提供非零项。它不同于 v，也不能邻接 v，否则 v,z 有第二个共同邻点。于是 vu 是一张异常表。不同 z 不能用同一 u，否则 w 与 u 有两个共同邻点。

## 3　矩阵秩只需付一次边界成本

设 J 为 T 到 E 的非零行集合，大小 j。记 r(v) 为异常度。上述单射给出每个相关边界位置上的逐点不等式

    r(v) >= deg_E(w) >= k        s+(k-1)j <= 2b

第二式先为每个活动端点保留一份，再为 J 加上 k 减一份。R 的 T 行至多 t 维，其余行只支撑于 J，因此

    rank R <= t+j       (k-1)rank R + s <= (k-1)t+2b

这比直接把边界块及其转置的秩相加更节省，因为 T 行的预算已含边界。

## 4　核验

Lean 检查三方向消失、非零和见证、列表单射及维数计费。程序在两张小摩尔图逐条有向边核验候选伙伴池两两不交。正文给出交换式到见证池的推导，不以小图作为57度存在性证据。

## 边界见证池

遍历有向边，验证所有第二步分支的伙伴池互不相交。末列为每种选定分支集的代表选择数。

      d     k       sets    union     choices
      3     1         60        2           2
      3     2         30        4           4
      7     1       2100        6           6
      7     2       5250       12          36
      7     3       7000       18         216
      7     4       5250       24        1296
      7     5       2100       30        7776
      7     6        350       36       46656

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P672.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S672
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
     
    theorem three (x y z : Int)
        (a : x = -y) (b : x = -z) (c : y = -z) : x=0  /\  y=0  /\  z=0 := by omega
    theorem witness (xs : List Int) (h : xs.sum != 0) :
        exists  a  in  xs, a != 0 := by
      induction xs with
      | nil => simp at h
      | cons x xs ih =>
        by_cases e : x = 0
        * simp [e] at h
          obtain <a,b,c> := ih h
          exact <a,by simp [b],c>
        * exact <x,by simp,e>
    theorem crossBudget (xs pool : List Nat) (f : Nat  ->  Nat)
        (nd : xs.Nodup) (mem : forall  x  in  xs, f x  in  pool)
        (unique : forall  x  in  xs, forall  y  in  xs, f x = f y  ->  x = y)
        (deg : 13 <= xs.length) : 13 <= pool.length :=
      Nat.le_trans deg (packing xs f pool nd mem unique)
    theorem rows (s j b t rank : Nat)
        (a : s+12*j <= 2*b) (c : rank <= t+j) :
        12*rank+s <= 12*t+2*b := by omega
    #print axioms packing
    #print axioms three
    #print axioms witness
    #print axioms crossBudget
    #print axioms rows
    end S672

