# 二倍起始权的移谱不等式

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

用两种权的真实方差检验删除前缀，在22度门槛下同时排除起始集至多1076点的全部151步记录。

## V　修正与彼得森计数

取第741篇向量 Y，设起始集大小 s，顶点总数 n 等于3250。Y 的坐标和为二倍 s 加 x，平方和为四倍 s 加 x。M 在常数上乘115，在正交补上范数为15。

    v=2s+x         a=233-4k       G=na-115v
    n ||Y*||^2 = n(4s+x)-v^2

对 X 示性向量和 Y 分别减均值，乘积下限变为 xG 除以 n。若 G 正且 x 正，平方约去一份 x，得到

    x G^2 <= 225(n-x)[n(4s+x)-v^2]

## 不能忽略权重差

令 k 为22，x 为151。即便 s 达1076，仍违反必要条件。对更小的 s 逐一验算，避免预设二次项的单调性。第690篇的单权计算需186步才给出相应排除。

## 核验范围

Lean 核验全部1077个规模的正间隙与严格比较。

固定最终并集大小1227，计算首次违反加权不等式的位置，再检查主门槛的所有较小规模。

## 不同门槛的前缀排除

固定最终并集大小1227，计算首次违反加权不等式的位置，再检查主门槛的所有较小规模。

      k    first x   max seed          positive margin
     13         70       1157             47577985000
     14         76       1151             97622707000
     15         82       1145             81513549000
     16         88       1139              4705519000
     17         96       1131             36046647000
     18        105       1122             68694990000
     19        114       1113             22310925000
     20        125       1102             34211450000
     21        137       1090             21886124000
     22        151       1076             35599642000
     23        166       1061              7774897000
     24        184       1043             31575375000
     25        204       1023             41586675000
     26        226       1001             30500197000

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P742.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S742
    def gap (s : Nat) := 145*3250-115*(2*s+151)
    def mass (s : Nat) := 3250*(4*s+151)-(2*s+151)^2
    abbrev impossible (s : Nat) := 151*(gap s)^2 <= 225*3099*mass s
    theorem checkAll : forall  i : Fin 1077, 0 < gap i.val  /\ 
        (2*i.val+151)^2 <= 3250*(4*i.val+151)  /\  not  impossible i.val := by
      decide +kernel
    theorem cutoff (s : Nat) (small : s <= 1076) (h : impossible s) : False :=
      (checkAll <s,by omega>).2.2 h
    #print axioms checkAll
    #print axioms cutoff
    end S742

