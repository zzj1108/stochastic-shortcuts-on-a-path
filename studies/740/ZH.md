# 全偶表的精确损失与等号条件

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

全偶时，三十倍彼得森数加二倍修正数至少4448加奇修正数。所有浪费可分成两类整数损失。

## IV　全偶分支的谱与边界

在一张表上记 p 为经过这对点的彼得森副本数，修正为 t，偏差指示为 h，修正非零指示为 z。由第700篇，p 加 t 等于1540减 e。全偶意味着 p 与 t 同奇偶，记这一位为 w。

    L = floor(p/2) + z - h >= 0

当 z 为零时若有偏差，p 至少二。此时零损失恰为 p 取二，正常表则只能取零。当 z 为一时零损失恰需偏差且 p 至多一。特别地，负一修正即使只有一个副本也会相消，损失至少一。

## 合计并保留相消

记 d 为非零修正数，m 为奇修正数，P 为副本数。每个副本含三十对非边，利用第739篇将损失与多出的偏差表分开。

    30P + 2d = 4448 + m + 2(b-2224) + 2 sum L

因此等号还要求每张负一修正表消失。若全部修正为零，单靠此式只得149，下一部分将利用顶点关联加强。

## 核验范围

Lean 验证逐表分解、零损失分类和合计消元。

按修正数值枚举小重数，列出零损失时允许的副本重数。

## 单表零损失

按修正数值枚举小重数，列出零损失时允许的副本重数。

       delta     p allowed
          -7     [1]
          -6     [0]
          -5     [1]
          -4     [0]
          -3     [1]
          -2     [0]
          -1     []
           0     [0, 2]
           1     [1]
           2     [0]
           3     [1]
           4     [0]
           5     [1]
           6     [0]
           7     [1]

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P740.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S740
    theorem entry (p : Nat) (t : Int) (a : ((p:Int)+t)%2=0) :
        let h : Nat := if (p:Int)+t=0 then 0 else 1
        let z : Nat := if t=0 then 0 else 1
        let L := p/2+z-h
        p+2*z=2*h+p%2+2*L  /\ 
        (L=0  iff  (z=0  /\  (p=0  \/  p=2))  \/  (z=1  /\  h=1  /\  p<=1))  /\ 
        (t = -1  ->  1 <= L) := by
      dsimp
      split <;> split <;> omega
    theorem balance (P d m b L : Nat) (f : 2224 <= b)
        (h : 30*P+2*d=2*b+m+2*L) :
        30*P+2*d=4448+m+2*(b-2224)+2*L  /\  (d=0  ->  149 <= P) := by omega
    #print axioms entry
    #print axioms balance
    end S740

