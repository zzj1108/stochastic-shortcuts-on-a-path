# 只使用五十八个点的整数矩界

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

零方向时若奇表非空，则至少1350张。仅需取一个覆盖中的58点，不需知道最小覆盖本身的结构。

## III　零方向支撑与列重

反设 B 小于1350。从第722篇选58个本点和至少58的点组成 S。设 U 大小 u，T 为 S 通往 U 的有向边数。对每个 U 点记其到 S 的邻点数 m，则 m 的和为 T。两个 S 点至多有一个共同邻点。

    sum m(m-1) <= 58(57) = 3306

任意整数 j 都有相邻整数乘积非负。选 j 为三，得六倍 m 至多为二阶阶乘项加十二，求和得到

    6T <= 3306+12u        T <= 551+2u

S 内 H 的度数和至少3364减 T，S 外活动点各至少二。这使 u 完全消失。

    2B >= 3364-T+2(u-58) >= 2697

所以 B 至少1349，再由偶性进到1350。选取固定58点的好处是覆盖较大时，任何这样的子集都能用于同一论证。

## 核验范围

Lean 证明一般整数切线及选定斜率下的消元。

按活动点数计算最优整数切线，并保留斜率六带来的统一下界。

## 斜率切换

按活动点数计算最优整数切线，并保留斜率六带来的统一下界。

       u    j    q cap    optimized    uniform
     100    6      625         2823       2697
     150    5      780         2768       2697
     200    4      913         2735       2697
     250    4     1038         2710       2697
     300    3     1151         2697       2697
     350    3     1251         2697       2697
     400    3     1351         2697       2697
     450    3     1451         2697       2697
     500    3     1551         2697       2697
     550    2     1651         2697       2697
     600    2     1726         2722       2697
     650    2     1801         2747       2697
     700    2     1876         2772       2697
     750    2     1951         2797       2697
     800    2     2026         2822       2697
     850    2     2101         2847       2697
     900    2     2176         2872       2697
     950    2     2251         2897       2697
    1000    2     2326         2922       2697
    1050    2     2401         2947       2697
    1100    2     2476         2972       2697
    1150    2     2551         2997       2697
    1200    2     2626         3022       2697
    1250    2     2701         3047       2697
    1300    2     2776         3072       2697
    1350    2     2851         3097       2697
    1400    2     2926         3122       2697
    1450    2     3001         3147       2697
    1500    2     3076         3172       2697

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P723.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S723
    theorem tangent (m j : Int) :
        2*j*m <= m*(m-1)+j*(j+1) := by
      have a : 0 <= (m-j)*(m-j-1) := by
        by_cases b : m <= j
        * exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        * exact Int.mul_nonneg (by omega) (by omega)
      rw [show m-j-1=m-(j+1) by omega,Int.sub_mul,Int.mul_sub,
        Int.mul_sub,Int.mul_add,Int.mul_one,Int.mul_comm m j] at a
      rw [Int.mul_sub,Int.mul_one,Int.mul_assoc]
      omega
    theorem floor (u T B : Nat) (a : 6*T <= 3306+12*u)
        (b : 3364+2*u <= 2*B+T+116) (p : B%2=0) :
        1350 <= B := by omega
    #print axioms tangent
    #print axioms floor
    end S723

