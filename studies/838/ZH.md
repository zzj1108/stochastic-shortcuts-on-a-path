# 二十一重见证的相交限制

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

最短割上若余量至多87，第二层有同层低度伙伴的点至多十四个。单纯计算第三层容量会得到更大的数。

## IV　共同覆盖与方向割

沿用第837篇的 X、Y、Z。若 y 在 Y 有 H 伙伴 p 也在 Y 且 H 度不超过八，标记 y。由第777篇的单射，y 的28个 Z 邻点中至多七个能在 AH 的 p 坐标消去。因此可从非零 Z 行中给每个标记选恰好21行。

记标记数 a、非零行数 n，令 j 为每行被选次数。任意两个不同标记至多共享一个原图邻点，故

    sum j=21a       sum j(j-1) <= a(a-1)
    441a^2 <= n sum j^2 <= n(a^2+20a)

## 小余量的后果

由第776篇，56n 至多116s。若 s 至多87，n 至多180。a 为零时结论显然，否则约去 a 便得261a 至多3600，即至多十三。为后续留一单位放宽为十四。

## 核验范围

Lean 从见证对数及平方和条件推出规模限制。

对不同余量比较按列容量与二阶矩得到的两种上限。

## 第三层行数的二阶限制

对不同余量比较按列容量与二阶矩得到的两种上限。

     excess   active cap   linear cap   moment cap
          0            0            0            0
          8           16           22            0
         16           33           45            1
         24           49           67            2
         32           66           91            3
         40           82          113            4
         48           99          136            5
         56          116          160            7
         64          132          182            8
         72          149          205           10
         80          165          227           11
         84          174          240           13
         85          176          243           13
         86          178          245           13
         87          180          248           13

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P838.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S838
    theorem marks (a n s J : Nat) (x : s <= 87) (b : 56*n <= 116*s)
        (c : J <= a*a+20*a) (d : 441*(a*a) <= n*J) : a <= 13 := by
      have u := Nat.mul_le_mul_right J (show n <= 180 by omega)
      apply Classical.byContradiction
      intro h
      have v := Nat.mul_le_mul_right a (show 14 <= a by omega)
      omega
    #print axioms marks
    end S838

