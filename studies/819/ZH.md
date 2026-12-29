# 二重列需要一个额外的活动邻点

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

零方向且所有二重列共享两个伙伴时，除两个伙伴及其外围邻点外，每个二重列还须占两个位置。

## II　副本重叠与奇修正

设 H 非空且 D 为零。写轻点 x 的两个 H 伙伴为 y、z。角图全偶迫使二者与 x 有同一中心 a，因此 y 与 z 不邻。假设所有轻点都有这两个伙伴。所有轻点均邻接 a。

由 AH 加 HA 等于 H，在 x、y 处 HA 为零，因为 y 不邻自己或 z。因此 AH 为一。必有邻接 x 且与 y 形成 H 边的活动点 b，不能用 a，因为 a 与 y 相邻。

## 不相交的三部分

每个轻点及其 b 都在两个伙伴及其各自除 a 外的邻域之外。对 b 而言，这是因为 x 与任一伙伴的共同邻点只能是 a。各 b 不邻 a，故不轻。若两个轻点共用 b 就构成四圈。

第656篇的交叉限制，或直接读 AH 的 x 列，保证伙伴除 a 外的56个邻点均活动。故若轻点数为 l，

    u >= 2+2(56)+l+l = 114+2l

## 核验范围

Lean 检验投影读数和单射后的基数不等式。几何上的不交性在正文。

枚举非邻伙伴和共同中心的其他邻点，验证每条分支除中心外均避开两个伙伴的邻域。

## 已知模型的中心排斥

枚举非邻伙伴和共同中心的其他邻点，验证每条分支除中心外均避开两个伙伴的邻域。

     degree    triples   branch size    collisions
          3         30             2             0
          7       5250             6             0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P819.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S819
    theorem force (h p : Bool) (a : (h ^^ p)=true) (b : p=false) :
        h=true := by cases h <;> cases p <;> simp_all
    theorem inject (u l b : Nat) (h : l <= b)
        (a : 2+2*56+l+b <= u) : 114+2*l <= u := by omega
    #print axioms force
    #print axioms inject
    end S819

