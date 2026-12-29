# 三十条非边的最短表示恰需二十项

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在假设的57度宿主中，彼得森副本非边集的最短分离三元组表示长度恰为20。任意表示至少十项只含两个副本点。

## I　单个彼得森副本的三元组表示

取一个诱导彼得森副本 C，要求三元组边界恰为 C 内全部非边。所有其他点对也必须核验为偶数。第804篇适用，因为 C 中每点有六个内部非邻点。

在一个星内取 i 个面。四面异或为空，零至四个面得到的边界大小依次为零、三、四、三、零。若 x 为恰含两个 C 点且该对属于此星的三元组数，则

    x >= 6-i(4-i)        i+x >= 4+(i-1)(i-2)

最小的剩余需求是两条。五个星的外部费用互不重复，内部面也有唯一归属。因此至少十个外部项，合计至少二十。每星取一个面，再用统一外点补全余边即可达到二十。

## 与简单除法的差距

若允许有共同中心的三元组，五元标签中的十个三角形恰好一次覆盖每条非边，十项即足够。它们全被分离条件排除。最优解中每星恰取一或两面，没有一项只含一个副本点。

## 核验范围

Lean 证明五个局部预算的累加和等号分类。可达性使用第804篇。

对所选面的四位掩码，列出边界、缺边和总费用。按元素交而非画图确定星。

## 单星全部选择

对所选面的四位掩码，列出边界、缺边和总费用。按元素交而非画图确定星。

      mask    faces     boundary    deficit    price
         0        0            0          6        6
         1        1            3          3        4
         2        1            3          3        4
         3        2            4          2        4
         4        1            3          3        4
         5        2            4          2        4
         6        2            4          2        4
         7        3            3          3        6
         8        1            3          3        4
         9        2            4          2        4
        10        2            4          2        4
        11        3            3          3        6
        12        2            4          2        4
        13        3            3          3        6
        14        3            3          3        6
        15        4            0          6       10

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P805.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S805
    def localOK (i x : Nat) := i <= 4  /\  6 <= x+i*(4-i)
    theorem point (i x : Nat) (h : localOK i x) :
        2 <= x  /\  4 <= i+x  /\  (i+x=4  ->  i=1  \/  i=2) := by
      unfold localOK at h
      have u : i=0  \/  i=1  \/  i=2  \/  i=3  \/  i=4 := by omega
      rcases u with a|a|a|a|a <;> subst i <;> simp at h <;> omega
    theorem add (L : List (Nat  x  Nat)) (h : forall  p  in  L, localOK p.1 p.2) :
        2*L.length <= (L.map Prod.snd).sum  /\ 
        4*L.length <= (L.map Prod.fst).sum+(L.map Prod.snd).sum := by
      induction L with
      | nil => decide
      | cons x xs ih =>
        have t := point _ _ (h x (by simp))
        have a := ih (fun p q => h p (by simp [q]))
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        omega
    #print axioms point
    #print axioms add
    end S805

