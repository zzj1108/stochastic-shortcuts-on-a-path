# 四种剩余图的统一连通判别

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

删除至多1314点后，若余图最小度至少13，则余图连通。由此可以分别在四个门槛上消去边比值。

## V　副本关联与零副本障碍

原图无三角形和四圈。余图中以任一点为根，每个第一层邻点除根外至少还有 k 减一个邻点，它们彼此不同且不在第一层。故分量大小至少为一加 k 的平方。

余图若不连通，取最小分量与其余部分，分别记大小 a 和 b。由保留至少1936点及 k 至少13，必有

    a >= 170        b >= 968
    13225 ab <= 225(3250-a)(3250-b)

后一式来自第789篇的无边估计。第一行使左端的下界已超过右端的上界，故余图连通。

## 四次独立应用

当 s 至多1135且追加剥离至多179点时，以上规模条件成立。对13、16、19、22各自剥离到停止，每次从相同的起始集重新开始。不同余图不需要共享边比值或边界行。

## 核验范围

Lean 核验二层邻域规模、两部分的混合矛盾和保留规模。

固定1936点的余图，比较二层邻域给出的分量下界与对侧至少968点时的混合差。

## 临界小分量

固定1936点的余图，比较二层邻域给出的分量下界与对侧至少968点时的混合差。

         k     tree size      mixing gap    excluded
         9            82      -576862000       False
        10           101      -323872250       False
        11           122       -44252000       False
        12           145       261998750        True
        13           170       594880000        True
        14           197       954391750        True
        15           226      1340534000        True
        16           257      1753306750        True
        17           290      2192710000        True
        18           325      2658743750        True
        19           362      3151408000        True
        20           401      3670702750        True
        21           442      4216628000        True
        22           485      4789183750        True

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P793.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S793
    theorem order (s x : Nat) (a : s <= 1135) (b : x < 180) :
        1936 <= 3250-s-x := by omega
    theorem tree (k : Nat) (a : 13 <= k) : 170 <= 1+k+k*(k-1) := by
      have t := Nat.mul_le_mul a (show 12 <= k-1 by omega)
      omega
    theorem connected (a b : Nat) (x : 170 <= a) (y : a <= b)
        (z : 1936 <= a+b) (h : 13225*(a*b) <= 225*((3250-a)*(3250-b))) : False := 
        by
      have c := Nat.mul_le_mul x (show 968 <= b by omega)
      have d := Nat.mul_le_mul (show 3250-a <= 3080 by omega)
        (show 3250-b <= 2282 by omega)
      omega
    #print axioms order
    #print axioms tree
    #print axioms connected
    end S793

