# 双重消去的精确局部余量

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

V 零行既消去邻接加和又强制方向复制。我们分离这两笔费用，给出取等时所有输入行的分割规律。

## I　运输奇偶与局部消去

设 x 邻接 z 且 V 的 z 行为零。由第751篇，AH 的该行也为零。把 z 邻点的 H 行按坐标相加，先在普通整数中保留次数 n，再看奇偶。每个 n 均为偶数，若根行在此处为一，则 n 至少二。

令 b 为这一根位。逐项把 n 减二倍 b 后除以二，再相加为 u。第753篇另给 k(z) 至少 d(x)，多出的位来自其他中心，个数记为 w。

    c(z)+k(z) = 2k(x)+d(x)+2u+w

## 取等的重构

当 u 为零时，其余邻点的行支撑必须把根行分割成互不重叠的部分，允许空部。根外坐标有任何重复都会使 u 为正。若 w 也为零，z 的奇表伙伴恰为 x 的所有方向邻点。

这项等号条件能检查逐点数据。即使只使用非负性，保留 d 这一项也会改变后面的覆盖门槛。

## 核验范围

Lean 检查逐项偶数余量与总费用的合并。

遍历四位根与三个补行，其中末行由相消确定，统计最小费用和取等次数。

## 零异或输入的余量分布

遍历四位根与三个补行，其中末行由相消确定，统计最小费用和取等次数。

     root mask    weight    minimum    equality cases
             0         0          0                 1
             1         1          2                 3
             2         1          2                 3
             3         2          4                 9
             4         1          2                 3
             5         2          4                 9
             6         2          4                 9
             7         3          6                27
             8         1          2                 3
             9         2          4                 9
            10         2          4                 9
            11         3          6                27
            12         2          4                 9
            13         3          6                27
            14         3          6                27
            15         4          8                81

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P755.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S755
    theorem coord (n b : Nat) (p : n%2=0) (q : b <= 1) (r : b <= n) :
        exists  u : Nat, n=2*b+2*u := by
      exact <n/2-b,by omega>
    theorem exactSlack (c a k d u w : Nat) (p : c=2*k+2*u) (q : a=d+w) :
        2*k+d <= c+a  /\  (c+a=2*k+d  iff  u=0  /\  w=0) := by omega
    #print axioms coord
    #print axioms exactSlack
    end S755

