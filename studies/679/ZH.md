# 彼得森副本交集的闭包与全偶分支的322界

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在所有 e 为偶的分支，我们证明十倍副本数 P 加八倍修正表数 d 至少3220。特别地，逐表交换平衡时若进入此分支，至少有322个副本。关键是无修正的活动顶点至少属于四个不同副本，且边界行需要双倍的关联预算。

## 1　两个副本共享多少远点

在假设的57度摩尔图中，两个不同诱导彼得森副本的交集，在任一副本内都对非邻点对的唯一共同邻点封闭。因为副本内部已存在这个点，而原图只允许一个。若交集含根 v，则其中与 v 不邻接的其余点至多两个。

后一句可作有限证明。把彼得森图标为五元集的二元子集，不交为邻，按字典序从零编号。由底集置换可取根为零。其远点编号一至六，邻点七至九。对每个非邻点对写出闭包蕴含式。例如一和二同时出现则六出现。

附录对余下九个布尔值穷尽验证，若满足全部三十条蕴含式，则要么十点全在，要么六个远点至多选中两个。前者违反副本不同。

## 2　把局部重数换算成端点成本

设 r 为顶点 v 处偏离1540的表数，c 为该点修正非零的表数，u 为包含它的副本数。由于第674篇每个未修正的异常对至少有两份，且每个副本给该点六个远点，故

    r <= 3u+c

若 r 正且 c 为零，先取一个经过 v 的副本。它的六个远点都必须再由其他副本覆盖，因为该点所有重数为偶。每个其他副本至多补两个，故 u 至少四。若 c 正，则四倍 c 已够支付。追加条件 r 至少22时，由第一式可直接推出更强的第二个成本。

    r>0  implies  u+4c >= 4       r>=22  implies  u+4c >= 8

## 3　换用最小度22的好点核

若活动端点数 s 至少805，仅第一档计费已足够。否则从这些端点出发按第671篇的方法删除剩余度小于22的点。若达到100步，前100点各至少有36个邻点落入大小 t 至多904的并集。混合界要求

    100(36*3250-57t)^2 <= 64(3150)t(3250-t)

取904也不成立，故再删至多99点。余图连通，因为分量至少485点，若分裂则较大一侧至少1173点，违反第671篇第三节的无边混合界。

## 4　边界行的第二档成本

由第672篇，记非零边界行数为 j，它们属于活动端点且每个 r 至少22。秩至多 s 加99加 j。第670篇及反对称分支保证秩至少904，因此 s 加 j 至少805。把每点成本求和，每份副本出现十次，每张修正表出现两次。

    10P+8d >= 4(s+j) >= 3220

当 s 已达805时取 j 为零即可。Lean 核验有标号闭包、两档计费、混合界数值与最终合并。由原图到闭包及谱秩的传递在正文。程序对所有根重新生成闭包条件。

## 所有真闭集的逐根计数

检查全部1024个点集，按闭集大小和相对根的远点数分组。

    size   remote     rooted
       1        0         10
       2        0         30
       3        0         30
       3        1         60
       4        0         10
       4        2         30
       5        2         60

## 最小度22的剥离证书

末列是按最坏剥离步数从904维所需的最小额外行数。

        s      t        strict gap     min J
        0    100     1175265000000       805
       60    160     1064138400000       745
      120    220      956802600000       685
      180    280      853257600000       625
      240    340      753503400000       565
      300    400      657540000000       505
      360    460      565367400000       445
      420    520      476985600000       385
      480    580      392394600000       325
      540    640      311594400000       265
      600    700      234585000000       205
      660    760      161366400000       145
      720    820       91938600000        85
      780    880       26301600000        25
      804    904        1108224000         1

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P679.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S679
    def closed (a b c d e f g h i : Bool) : Bool :=
      (!true || !a || i) &&
      (!true || !b || h) &&
      (!true || !c || g) &&
      (!true || !d || i) &&
      (!true || !e || h) &&
      (!true || !f || g) &&
      (!a || !b || f) &&
      (!a || !c || e) &&
      (!a || !d || i) &&
      (!a || !g || f) &&
      (!a || !h || e) &&
      (!b || !c || d) &&
      (!b || !e || h) &&
      (!b || !g || f) &&
      (!b || !i || d) &&
      (!c || !f || g) &&
      (!c || !h || e) &&
      (!c || !i || d) &&
      (!d || !e || c) &&
      (!d || !f || b) &&
      (!d || !g || c) &&
      (!d || !h || b) &&
      (!e || !f || a) &&
      (!e || !g || c) &&
      (!e || !i || a) &&
      (!f || !h || b) &&
      (!f || !i || a) &&
      (!g || !h || true) &&
      (!g || !i || true) &&
      (!h || !i || true)
    theorem remote : forall  a b c d e f g h i : Bool,
        closed a b c d e f g h i = true  -> 
        (a && b && c && d && e && f && g && h && i) = true  \/ 
        a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat <= 2 := by decide +kernel
    theorem load (t c r : Nat) (active : 0 < r) (mass : r <= 3*t+c)
        (overlap : 0 < t  ->  c=0  ->  6 <= 2*(t-1)) : 4 <= t+4*c := by
      by_cases h : c=0
      * have e := overlap (by omega) h
        omega
      * omega
    theorem boundary (t c r : Nat) (active : 22 <= r) (mass : r <= 3*t+c) :
        8 <= t+4*c := by omega
    theorem growth (s t : Nat) (h : s <= t) (l : t <= 1625) :
        s*(3250-s) <= t*(3250-t) := by
      have e := Nat.mul_le_mul_left (t-s) (show s+t <= 3250 by omega)
      have w := Nat.mul_le_mul_right s h
      have z := Nat.mul_le_mul_right t h
      have p := Nat.mul_le_mul_right 3250 h
      simp only [Nat.mul_add,Nat.sub_mul,Nat.mul_comm s t] at e w z
      rw [Nat.mul_sub,Nat.mul_sub t 3250 t]
      omega
    theorem obstruction (t : Nat) (cap : t <= 904)
        (mix : 100*(36*3250-57*t)^2 <= 64*(3250-100)*(t*(3250-t))) :
        False := by
      have u := growth t 904 cap (by decide)
      have p : 36*3250-57*904 <= 36*3250-57*t := by omega
      have q := Nat.mul_le_mul p p
      simp only [Nat.pow_two] at mix
      omega
     
    theorem conclusion (s j p d rem rank : Nat)
        (wt : 4*(s+j) <= 10*p+8*d)
        (peel : s <= 804  ->  rem <= 99)
        (upper : s <= 804  ->  rank <= s+rem+j)
        (low : s <= 804  ->  904 <= rank) :
        3220 <= 10*p+8*d := by
      by_cases h : s <= 804
      * have a := peel h
        have b := upper h
        have c := low h
        omega
      * omega
    #print axioms remote
    #print axioms load
    #print axioms boundary
    #print axioms growth
    #print axioms obstruction
    #print axioms conclusion
    end S679

