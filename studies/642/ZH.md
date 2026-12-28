# 四方向顶点上的五圈配对与完全图覆盖

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

设所有非边的彼得森副本重数均为偶数。我们证明副本并图的四度点有严格的局部结构。经过它的副本组成一个无三圈的四点完全图覆盖，每条关联边经过相同数量的副本。由此得到统一的八重下界。

## 1　并图与星

在假设的参数 (3250,57,0,1) 简单图中，用 Y 表示所有诱导彼得森副本的并，只保留副本使用的边。固定 Y 中的点 x。每个过 x 的副本取三个邻点，称为方向。每个方向下还有两个距 x 为二的点，称作叶。不同方向的叶互异，因为原图无四圈。

两个副本的交集对非邻点对的共同邻点封闭。由第640篇的闭集分类，真交集至多五点。若共用中心及三个方向，便不能再共有叶。否则共有该叶和它在另一方向下的配对点，交集至少六点。由叶必须重复可知 Y 的度至少四。

## 2　每片叶恰好重复一次

设 x 的方向仅有四个，按遗漏的方向给副本分型。固定一片叶及其方向。允许的类型有三个，同型不能重复。该叶在经过 x 的副本中的出现数等于一个正偶数，即它与 x 这条非边的重数。因此恰出现两次。

两种不同的型共享两个方向 i,j。若两副本还共享方向 i 的一片叶，则它与 j 的共同邻点是方向 j 的一片共有叶。五个共有点构成五圈。交集已达上限，不能再有任何共有叶。

## 3　局部双射

以过 x 的副本为点，以共有上述五圈为边。固定一个副本，把其余三个型的邻居数记为 a,b,c。它在每个方向的两片叶分别指向两个不同伙伴，伙伴只能来自保留此方向的另外两型，故

    a + b = b + c = c + a = 2

解为三个一。每个颜色对之间都是完美匹配，四个纤维等大，记大小为 k。每个方向被三种型选用。因每片叶重复一次，各方向下实际出现的叶也恰有 3k 片。

## 4　为什么覆盖没有三圈

若覆盖中有三圈，三个型互异，它们共同保留唯一方向 u。在原图边 xu 的矩形表示中，三个行对是另外三个方向的全部二元子集。三个列对两两相交，且没有一个列标能出现三次。故列对同样是三个标号的全部二元子集。

将两侧按遗漏的矩形编号，第641篇的同号格点三圈随即出现。这个矛盾只用所取三个矩形，其他矩形是否存在无关。因此覆盖无三圈。

## 5　从覆盖转为下界

记 t 为过 x 的副本数，m 为某条关联边的重数。四度时 t 为 4k，m 为 3k。第641篇给出 m 至少四，故 k 至少二。任一邻点在 Y 中还有 3k 个不同叶邻点，因此四度点只能邻接至少七度的点。

若度 d 至少五，则 t 为偶数，且三倍 t 至少为四倍 d，仍有 t 至少八。设副本总数为 P，并图点数为 s。由第639篇，在每条非边分离运输的二循环总数恰等于偶置换数时，全偶分支满足

    10P >= 8s >= 456        P >= 46

## 6　有限检验与限制

选定基图的一棵星形生成树，沿树运输编号可令三条树边的匹配全为恒等。程序穷举剩下三条边的排列。两层时八种中恰有一种无三圈，三层有六种。它们只是候选覆盖，尚须检验叶之间的其他边。

Lean 检查叶重数、三个伙伴方程、匹配等势与下界推导，以及给定三条格边后的矛盾。封闭性、覆盖构造和格边的来源在正文证明。

## 标准化覆盖的三圈分布

固定三条树边的匹配，枚举另三条。保留纤维标号。

     k    t    m   triads     covers   admissible
     1    4    3       4          1      False
     2    8    6       0          1       True
     2    8    6       4          6      False
     2    8    6       8          1      False
     3   12    9       0          6       True
     3   12    9       2         72      False
     3   12    9       3          8      False
     3   12    9       4         27      False
     3   12    9       5         72      False
     3   12    9       6         12      False
     3   12    9       8         18      False
     3   12    9      12          1      False
     4   16   12       0        321       True
     4   16   12       1        864      False
     4   16   12       2       2256      False
     4   16   12       3       2112      False
     4   16   12       4       3684      False
     4   16   12       5       1152      False
     4   16   12       6       2112      False
     4   16   12       7        704      False
     4   16   12       8        246      False
     4   16   12       9        288      False
     4   16   12      10         48      False
     4   16   12      12         36      False
     4   16   12      16          1      False

## 度数门槛

末列假设全体支撑点有同一度数下限，且支撑至少57。

      d     4d   min t   slack   lower(P)
      4     16       8       8         46
      5     20       8       4         46
      6     24       8       0         46
      7     28      10       2         57
      8     32      12       4         69
      9     36      12       0         69
     10     40      14       2         80
     11     44      16       4         92
     12     48      16       0         92
     13     52      18       2        103
     14     56      20       4        114
     15     60      20       0        114
     16     64      22       2        126
     17     68      24       4        137
     18     72      24       0        137
     19     76      26       2        149
     20     80      28       4        160
     21     84      28       0        160

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P642.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S642
    theorem leaf (n : Nat) (h : n <= 3) (hp : n > 0)
        (he : n % 2 = 0) : n = 2 := by omega
     
    theorem partners (a b c : Nat) (h : a + b = 2)
        (j : a + c = 2) (k : b + c = 2) : a = 1  /\  b = 1  /\  c = 1 := by
      omega
     
    theorem matchSizes (a b c d ab bc cd : Nat)
        (h : a = ab  /\  b = ab) (i : b = bc  /\  c = bc)
        (j : c = cd  /\  d = cd) : a = b  /\  b = c  /\  c = d := by omega
     
    theorem structureAtFour (k t m leaves : Nat)
        (e : t = k + k + k + k) (f : m + k = t)
        (g : 2 * leaves = 2 * m) (h : 4 <= m) :
        2 <= k  /\  8 <= t  /\  6 <= m  /\  leaves = 3 * k := by omega
     
    theorem incidence (d t : Nat) (minD : 4 <= d)
        (budget : 4 * d <= 3 * t) (even : t % 2 = 0)
        (low : d = 4  ->  exists  k : Nat, t = 4 * k) :
        8 <= t := by
      by_cases h : d = 4
      * obtain <k, hk> := low h
        omega
      * omega
     
    theorem global (s p : Nat) (hs : 57 <= s) (sum : 8 * s <= 10 * p) :
        46 <= p := by omega
     
    theorem noTriangle {V : Type} (E : V  ->  V  ->  Prop)
        (girth : forall  i j k, E i j  ->  E j k  ->  E k i  ->  False)
        (v : Fin 3  ->  V) (a : E (v 0) (v 1)) (b : E (v 1) (v 2))
        (c : E (v 2) (v 0)) : False := girth _ _ _ a b c
    #print axioms leaf
    #print axioms partners
    #print axioms matchSizes
    #print axioms structureAtFour
    #print axioms incidence
    #print axioms global
    #print axioms noTriangle
    end S642

