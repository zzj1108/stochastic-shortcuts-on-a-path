# 不重复非边的副本族与共享三元组

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若选中的副本没有共同非边，奇权三元组的外部贡献最多共享三次。保留共享次数得到带精确余量的打包界。

## II　副本重叠与奇修正

取 n 个诱导彼得森副本，任两个没有共同非边。用第801篇奇权族 U 检查每个副本。令 r 是在这些副本内 M 缺少的非边总数。记 I 为完全落入其中一个副本的三元组数。

一项若内部命中，三对都已使用，不能再命中另一副本的两个点。对其余项，令 a(j) 计恰好在 j 个副本各命中两点的项数。每个命中占用一个不同的非边，故 j 至多三。

    20n <= r+I+a(1)+2a(2)+3a(3)
    20n+2I+3a(0)+2a(1)+a(2) <= r+3F

第一行逐副本相加第812篇。若选中副本顶点互不相交，两个二点命中已需要四点，故直接得到 F 加 r 至少二十倍 n。若仅非边不交，第一行保留了哪些共享导致损失。

## 核验范围

Lean 检验多重计费的消元及取整。共享上限使用非边不交。

穷举一至十二项分配给四种接触类型的全部计数分拆，核对费用差。

## 按接触次数分布

穷举一至十二项分配给四种接触类型的全部计数分拆，核对费用差。

       size    distributions    max sharing gain
          1                4                   2
          2               10                   4
          3               20                   6
          4               35                   8
          5               56                  10
          6               84                  12
          7              120                  14
          8              165                  16
          9              220                  18
         10              286                  20
         11              364                  22
         12              455                  24

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P813.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S813
    theorem packing (n r I a b c d F : Nat) (p : I+a+b+c+d=F)
        (q : 20*n <= r+I+b+2*c+3*d) :
        20*n+2*I+3*a+2*b+c <= r+3*F  /\  (c+d=0  ->  20*n <= r+F) := by omega
    theorem ceilThird (F : Nat) (a : F%2=0) (p : 20 <= 3*F) : 8 <= F := by omega
    #print axioms packing
    #print axioms ceilThird
    end S813

