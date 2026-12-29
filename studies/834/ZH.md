# 长割与六十点支撑的局部余量

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

不对称方向的较小割侧若至少62点，则割边至少3390条。六十点情形中，每个内点恰好邻接一个超出基准的点。

## IV　共同覆盖与方向割

第771至772篇给出被邻接矩阵在二元域固定的较小割侧 X。大小 u 为偶，介于58与1625。令 Q 为割长。由二步路计数和谱估计

    3Q+u^2 >= 226u         65Q+u^2 >= 3250u

把两式逐个比较，u 至少62时下限为3390。现在取 u 等于60，记 q 为通向 X 的度数。内点的基准为一，外点为二，但只在邻接 X 时使用后者。

## 逐个内点的余量

固定内点 x。在其邻域内对 q 求和，由摩尔恒等式得到116减 q(x)。邻点的基准之和恰为114减 q(x)。余量为二，各项为非负偶数，故恰有一项等于二。每个正 q 的点都在某个这种邻域内。

因此内点度仅一或三，外点仅零、二或四。设三度点 a 个，四度点 b 个。它们在 X 上的邻域给出分割，但不要求三度点必相互配对。

    3a+4b=60             Q=3360-2a

## 核验范围

Lean 验证两项割估计的交接及余量总数关系。

按内部三度和外部四度点数列出割长及其对两种表数的下限。

## 六十点的缺陷分布

按内部三度和外部四度点数列出割长及其对两种表数的下限。

      inside 3    outside 4    cut    half
             0           15   3360    1680
             4           12   3352    1676
             8            9   3344    1672
            12            6   3336    1668
            16            3   3328    1664
            20            0   3320    1660

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P834.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S834
    theorem large : forall  i : Fin 1626, let u := i.val
        62 <= u  ->  3*3389+u*u < 226*u  \/  65*3389+u*u < 3250*u := by decide 
        +kernel
    theorem partitionCounts (a b Q I : Nat) (x : 3*a+4*b=60)
        (y : I=60+2*a) (z : Q+I=57*60) :
        a%4=0  /\  3320 <= Q  /\  Q+2*a=3360 := by omega
    #print axioms large
    #print axioms partitionCounts
    end S834

