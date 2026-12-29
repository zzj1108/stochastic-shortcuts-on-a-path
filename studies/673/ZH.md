# 负五圈的局部奇偶与边界覆盖障碍

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在全偶且偏离1540的非边至多1065条的假设下，若赋号对称，第671篇连通核上的公共边比值必被四整除。我们用原图五圈在每个顶点成对计入的性质，把一个同余问题变成边界上的加权覆盖问题。

## 1　一个顶点上的奇偶障碍

对于实对称赋号 G，令 a(xy) 为经过边 xy 的负五圈数。第668篇计数给出比值如下。

    Q(xy)/G(xy)=3136-2a(xy)

固定顶点 w。对其57条关联边求 a 的和，每个经过 w 的负五圈恰出现两次，故和为偶。若这些边的比值全部同余于二模四，则57个 a 全奇，矛盾。

## 2　从一条异常边到整个核心

设异常对有 b 条，端点集大小 s，按第666篇 s 不超过 b。按第671篇取连通好点核 E，补集大小 t 至多 s 加73。由第672篇，核内边比值相同，记为 h。反设 h 同余二模四。

对每个 w 属于 E，第一节保证能指定一名核外邻点 v，使相应边比值不等于 h。记 r(v) 为异常度。第672篇的逐点单射给出 r(v) 至少等于 w 的核内度。每个 v 至多被57个不同 w 选中。

先从每个活动点保留一个异常度单位，剩下二倍 b 减 s 份。于是

    sum_{w in E} (deg_E(w)-1) <= 57(2b-s)

## 3　下界必须保留初始端点数

对 E 和补集用第671篇的混合界，割边数至多65乘两个大小之积再除以3250。核内有向边数至少为核大小乘57再减这个割。因此

    (3250-t)(2800-t) <= 2850(2b-s)

左边在允许范围内随 t 下降。取 t 为 s 加73，b 为1065，写 x 为1065减 s。左边减右边化为

    (2112+x)(1662+x)-2850(1065+x) = 474894+924x+x^2

这对每个非负 x 都严格为正，矛盾。因比值必为偶，余下的可能只有四的倍数。

## 4　可复核性

Lean 证明奇数列表的余数、57条边的矛盾和参数消元。程序枚举三度彼得森图全部32768种赋号逐点核验五圈计数，再扫描57度问题的全部端点数。反对称矩阵无需本论证，其核内比值已为零。

## 三度图全部赋号

逐顶点核查负五圈数为奇的关联边总数为偶。

     edges      signings
         0          2048
         8         30720

## 边界覆盖的不可行余量

固定异常对预算1065，逐个检查初始端点数。

        s     t         low        high     margin
        0    73     8663679     6070500    2593179
       75   148     8226504     5856750    2369754
      150   223     7800579     5643000    2157579
      225   298     7385904     5429250    1956654
      300   373     6982479     5215500    1766979
      375   448     6590304     5001750    1588554
      450   523     6209379     4788000    1421379
      525   598     5839704     4574250    1265454
      600   673     5481279     4360500    1120779
      675   748     5134104     4146750     987354
      750   823     4798179     3933000     865179
      825   898     4473504     3719250     754254
      900   973     4160079     3505500     654579
      975  1048     3857904     3291750     566154
     1050  1123     3566979     3078000     488979
     1065  1138     3510144     3035250     474894

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P673.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S673
    theorem parity (a h : Int) (ratio : h=3136-2*a)
        (bad : h%4=2) : a%2=1 := by omega
    theorem oddValency (xs : List Int)
        (h : forall  x  in  xs, x%2=1) :
        xs.sum%2=(xs.length:Int)%2 := by
      induction xs with
      | nil => simp
      | cons x t ih =>
        have e := h x (by simp)
        have f := ih (fun y a => h y (by simp [a]))
        simp only [List.sum_cons,List.length_cons]
        omega
    theorem localObstruction (xs : List Int) (len : xs.length=57)
        (pairs : xs.sum%2=0) (h : forall  x  in  xs, x%2=1) : False := by
      have e := oddValency xs h
      omega
    theorem excess (x : Nat) :
        2850*(1065+x) < (2112+x)*(1662+x) := by
      simp only [Nat.mul_add,Nat.add_mul]
      omega
    theorem exclusion (s t b : Nat) (a : s <= b) (c : b <= 1065)
        (p : t <= s+73)
        (flow : (3250-t)*(2800-t) <= 2850*(2*b-s)) : False := by
      have l := Nat.mul_le_mul (show 2112+(1065-s) <= 3250-t by omega)
        (show 1662+(1065-s) <= 2800-t by omega)
      have m := excess (1065-s)
      omega
    #print axioms parity
    #print axioms oddValency
    #print axioms localObstruction
    #print axioms excess
    #print axioms exclusion
    end S673

