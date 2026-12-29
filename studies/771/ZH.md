# 不对称方向的无损投影

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

方向矩阵不对称时，第751篇的线性投影仍成立。消去附加项所需的条件是割标记被邻接矩阵固定。

## III　整体费用与奇修正

令 A 为原图邻接，F 为单位阵加 A。第655篇第三节在使用对称性之前已得到对称边矩阵 L 及其行和 g。取 H 为奇表图，D 为 AH 在原图边上的限制。所有矩阵在二元域计算。

    H+AH+HA=FLF      D=L+diag(g)A       Ag=g

最后一式因 g 为 A 乘一偶重向量且 A 的平方等于 A 加全一矩阵 J。把 D 代入，差项可直接化简。

    F diag(g) A F = F diag(g) J = (Fg) 1^t = 0

若把割的两侧互换，g 多一个常数向量，F 仍消去它。D 的行重为偶，因为每个角图的奇度点数为偶，列重为偶，因为 H 各行偶且每个伙伴有唯一中心。

## 仍需区分的度数

因此 V 等于 H 加 FD 时仍有 AV 等于 VF 等于 AH。第752篇的行重公式却要改动，因为返回根的数量是方向入度，加入的方向行大小是出度。

## 核验范围

Lean 检查二元展开、固定向量消去和常数选择无关性。

枚举三度图全部标记以及七度图由两列相加生成的标记，逐行验证误差项为零。

## 固定标记的实测

枚举三度图全部标记以及七度图由两列相加生成的标记，逐行验证误差项为零。

     degree    labels checked   largest support    nonzero errors
          3               32                10                 0
          7             1225                14                 0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P771.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S771
    theorem cancel (g ag : Bool) (h : g=ag) : (g ^^ ag)=false  /\ 
        ((!g) ^^ (!ag))=false := by subst ag; cases g <;> decide
    theorem matrix (d l g a : Bool) (h : d=(l ^^ g ^^ a)) (p : g=a) :
        d=l := by subst a; subst d; cases g <;> cases l <;> decide
    #print axioms cancel
    #print axioms matrix
    end S771

