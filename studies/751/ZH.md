# 分离运输的奇偶矩阵与双侧投影

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

从有向运输记录恢复一个二元矩阵 V。它同时满足两侧投影相等和原图边读数不变，把奇表与方向放入同一个线性方程。

## I　运输奇偶与局部消去

假设 X 为参数 (3250,57,0,1) 的简单图，A 为邻接矩阵。每对非邻点有唯一共同中心。第615、621篇把每对的3080个分离运输化为54点置换，记 e 为偶置换数，T 为循环分解中的二循环总数。若 p 计包含这一对的诱导彼得森副本，则

    p+T=1540       delta=T-e       H(x,y)=e mod 2

原图边及对角处 H 为零。下文矩阵在二元域计算。令 D 为 AH 在边上的限制，F 为单位阵加 A。本篇及后续局部估计假定 D 对称。第651、655篇给 H 和 D 行和为零及下式。

    H+AH+HA=FDF          AF=FA=J

## 保留方向的单侧改写

令 V 为 H 加 FD。因 D 列和为零，有 AFD 为零。原方程给出

    AV=AH=VF             H=V+FD

反之，只要有 D 的列和条件与 V 的定义，两侧相等就恢复原方程。V 一般不对称。在原图边上 AD 为零，因为没有三角形，而在对角线上它是 D 的偶度。因此 V 在边上等于 D 且对角为零。

## 可检验的必要条件

若 P 为零，H 就是奇修正图。于是任一候选修正图必须通过此投影检验。即使检验通过，仍需独立验证运输可实现性。

## 核验范围

Lean 逐坐标核验投影转换和逆向还原。图的输入恒等式由前序证明提供。

两个小模型以五圈作 D，以 FDF 作代数测试输入 H，核对投影转换和 FD 的边读数，不要求 H 来自运输。

## 二元矩阵的独立检验

两个小模型以五圈作 D，以 FDF 作代数测试输入 H，核对投影转换和 FD 的边读数，不要求 H 来自运输。

     degree    cycle size     nonzero V     common image
          3           5            50              0
          3           5            50              0
          3           5            50              0
          3           5            50              0
          3           5            50              0
          3           5            50              0
          7           5           410              0
          7           5           410              0
          7           5           410              0
          7           5           410              0
          7           5           410              0
          7           5           410              0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P751.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S751
    theorem project (h a b f j : Bool) (z : j=false) :
        ((h ^^ a ^^ b)=f)  iff  ((a ^^ j)=(h ^^ b ^^ f)) := by
      subst j
      cases h <;> cases a <;> cases b <;> cases f <;> decide
    theorem inverse (h t : Bool) : (h ^^ t ^^ t)=h := by
      cases h <;> cases t <;> decide
    #print axioms project
    #print axioms inverse
    end S751

