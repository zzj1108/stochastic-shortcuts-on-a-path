# 余项除四后的二元交换空间

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

全偶分支中的奇表矩阵已经消失。我们从整数余项再提取一位，证明偶运输数同余于二模四的非边构成偶度图，并恢复伴随的边标签至多相差一次整体翻转。

## 1　整数除法先于约化

记 A 为假设的57度摩尔图的邻接矩阵，G 为第638篇恢复的赋号矩阵。第681篇的 Q 在非边上等于二倍偏差乘匹配符号，在边上也被四整除，对角全零。故可定义

    K=(Q/4) mod 2        K=U+L        AK=KA

这里 U 取非边部分，L 取原图边部分。交换性来自整数等式先除四再约化，G 的两个方向约化后均为 A。U 的项为 e 减1540再除二的奇偶，故恰标记 e 同余二模四的位置。

## 2　对角消去决定远点行和

在二元域，A 的平方等于 A 加全一矩阵 J，故 K 也与 J 交换。于是 K 每一行的和为同一位 r。对称零对角矩阵在二元域给出交替双线性型，因此 AKA 的对角为零。

    AKA=K A^2=KA+KJ

KA 的第 x 个对角项就是 L 的第 x 行和，KJ 的对应项为 r。因此 L 每一行的和均为 r，U 每行的和都为零。特别是非空 U 包含圈。不能由此限定圈长为五，因为 U 的边并非原图边。

## 3　从非边解出边标签

在二步路 x,y,z 的两端比较交换式。唯一共同邻点保证 L 的贡献各只有一项。

    L(x,y)+L(y,z)=(AU+UA)(x,z)

这给出相邻两条边的标签差。任取一条边指定初值，沿线图生成树即可恢复全部标签。所有非树边还必须满足一致性，原图边位置还须满足 AU 与 UA 相等。反过来这两类检查与自动满足的对角一起足以恢复完整交换式。

若 U 为零，则 L 全零或等于 A。故此时对称或反对称赋号的所有边比值在模八下恒同，可能的共同余数为零或四。再指定 r 就可唯一选择，因为原图度为奇。

## 4　核验与限制

Lean 检查成对抵消、行和、逐角传递与整数提升。程序在三度图上直接消去全部45个无序位置的交换方程，并逐点验证行和结论。该模型检验必要条件，不把任意交换矩阵解释成运输。

## 三度交换空间的线性检查

两项余数对应远点行和与相对零号点的边行和之差。

       v   rank    null   remote     edge
       0     28      17        0        0
       1     28      17        0        0
       2     28      17        0        0
       3     28      17        0        0
       4     28      17        0        0
       5     28      17        0        0
       6     28      17        0        0
       7     28      17        0        0
       8     28      17        0        0
       9     28      17        0        0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P682.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S682
    def sum (xs : List Bool) := xs.foldr (fun x y => x ^^ y) false
    theorem double (xs : List Bool) :
        sum (xs ++ xs) = false := by
      have dist : forall  a b : List Bool, sum (a++b) = (sum a ^^ sum b) := by
        intro a b
        induction a with
        | nil => simp [sum]
        | cons x t ih =>
          change (x ^^ sum (t++b)) = (x ^^ sum t ^^ sum b)
          rw [ih,Bool.xor_assoc]
      rw [dist]
      simp
    theorem row (r s t : Bool) (decomp : (s ^^ t) = r)
        (diag : (t ^^ r)=false) : s=false  /\  t=r := by
      cases r <;> cases s <;> cases t <;> simp_all
    theorem transfer (a b c d : Bool) (h : (a ^^ b)=(c ^^ d)) :
        (a ^^ c)=(b ^^ d) := by
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all
    theorem lift (m n h : Int) (a : m%2=n%2)
        (b : h=4*m) : (h-4*n)%8=0 := by omega
    #print axioms double
    #print axioms row
    #print axioms transfer
    #print axioms lift
    end S682

