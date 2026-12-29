# 四次余项的顶点覆盖与不交位置下界

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

全偶分支下，在对称赋号中任选实际边比值 h，或在反对称赋号中取零。四次余项减 h 倍赋号邻接后，其非零位置图的顶点覆盖至少614点，且存在至少409个端点互异的位置。

## 1　只保留四种谱预算

采用第681篇的 G、Q，令 R 为 Q 减 hG。两种选择都使 R 实对称、对角为零。反对称时，第667篇对正平方特征值空间的偶维性证明给出四元组预算。对称时取多项式

    p_h(t)=t^4-169t^2-ht+3192

不可约时仍用四元组。可约时由第668篇，合并整体反号后整数根只有八个候选。第681篇在不限制偏差数的条件下给出 h 被四整除，故只余根一、三、七，对应比值3024、584、负384。

## 2　可审计的整数成本

设 r 为秩。四元组数 z 满足下式第一行。根一与三的不可约三次商都有非实根，故仅整根能贡献核，重数记 m。根七允许另有 k 组三次共轭根。代入第669篇的平方迹证书，四种情形分别要求

    r+4z=3250       31418z <= 14355250
    r+m=3250        40043584m <= 65646672000
    r+m=3250        30206016m <= 57015504000
    r+m+3k=3250     1653796m+4964178k <= 3346622500

最小保证为1227维。此处保留整数组的联合限制，不需要假定余项已集中于小区域。

## 3　两种组合读法

若 c 个点覆盖 R 的支撑图，先保留这些行，其余行都支撑于相应 c 列。总秩至多二倍 c，故 c 至少614。支撑图使用所有非零非对角位置，包含偏差非边和比值不同的原图边。

对称矩阵有非零的 r 阶主子式。确实特征多项式对应系数是全部 r 阶主子式之和，且等于非零特征值之积再乘符号。取该子式的一个非零置换项。因对角为零，无单点圈。长度 l 的圈可抽出 l 除以二向下取整个不交位置，至少为 l 的三分之一。因此总匹配数至少409。

## 4　核验范围

Lean 统一处理四种重数预算和有限圈列求和。程序逐类优化并独立检查所有阶数至3250的圈分拆。主子式存在性与谱分类由正文及前篇给出。匹配位置不保证全是非边。

## 四种重数预算

末两列只使用秩与零对角，无需副本数。

    case       null   rank   cover    match
    packet     1824   1426     713      476
    one        1639   1611     806      537
    three      1887   1363     682      455
    seven      2023   1227     614      409

## 置换圈的最小匹配

枚举允许的圈长求最小总贡献，列出秩门槛附近的值。

     order    min match
      1219          407
      1220          407
      1221          407
      1222          408
      1223          408
      1224          408
      1225          409
      1226          409
      1227          409
      1228          410
      1229          410
      1230          410
      1231          411
      1232          411
      1233          411
      1234          412
      1235          412

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P683.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S683
    inductive Packet (r : Nat) : Prop where
      | full (z : Nat) (a : r+4*z=3250) (b : 31418*z <= 14355250)
      | one (m : Nat) (a : m+r=3250) (b : 40043584*m <= 65646672000)
      | three (m : Nat) (a : m+r=3250) (b : 30206016*m <= 57015504000)
      | seven (m k : Nat) (a : m+3*k+r=3250)
          (b : 1653796*m+4964178*k <= 3346622500)
    theorem rankFloor (r : Nat) (h : Packet r) : 1227 <= r := by
      cases h <;> omega
    theorem cover (r c : Nat) (h : Packet r) (e : r <= 2*c) : 614 <= c := by
      have a := rankFloor r h
      omega
    theorem matching (r m : Nat) (h : Packet r) (a : r <= 3*m) : 409 <= m := by
      have b := rankFloor r h
      omega
    theorem cycleCost (l : Nat) (a : 2 <= l) : l <= 3*(l/2) := by omega
    theorem combine (L : List Nat) (h : forall  x  in  L, 2 <= x) :
        L.sum <= 3*(L.map (fun x => x/2)).sum := by
      induction L with
      | nil => simp
      | cons x t ih =>
        have a := cycleCost x (h x (by simp))
        have b := ih (fun y m => h y (by simp [m]))
        simp only [List.map_cons,List.sum_cons]
        omega
    #print axioms rankFloor
    #print axioms cover
    #print axioms matching
    #print axioms cycleCost
    #print axioms combine
    end S683

