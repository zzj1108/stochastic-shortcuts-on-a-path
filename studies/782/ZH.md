# 整根七的三次共轭族与六的平移

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在谱秩最弱的整根七分支，删去核及负六特征空间后，剩余平移行列式带有可计数的二因子。

## IV　全偶表的谱约束

沿用第781篇。第668、683篇把最低秩问题归至边比值负384，整根七。令 m 为七的重数，k 为不可约三次商每一根的重数。此处 m 只在本部分表示谱重数。

    t^4-169t^2+384t+3192=(t-7)(t^3+7t^2-120t-456)

三次商模二为 t 平方乘 t 加一，整根七不消耗零根。删去这两类空间，剩余维数 r。再删去负六的全部 h 维，限制到其余有理正交补 U。

    r=3250-m-3k          nullity_2(G on U)=1520-2k-h

## 从模二到实绝对值

在第781篇格基上将 G 加六倍单位阵。模二核未变，且实行列式非零。模二消行可用交换整行及加另一行提升，故有相应条数的全偶行，每行提出一个二。于是

    product_{x on U} abs(x+6) >= 2^(1520-2k-h)

若不先删除负六，零行列式不能给出正下界。最后会给被删的 h 项单独计费。

## 核验范围

Lean 核验模二因子预算以及平移因子的系数关系。

穷举二阶小整数矩阵，对非零行列式比较二进赋值和模二核维数。

## 小整数矩阵的整除检验

穷举二阶小整数矩阵，对非零行列式比较二进赋值和模二核维数。

      nullity    minimum v2     maximum v2    tested
            0             0              0      6120
            1             1              5      7192
            2             2              5       496

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P782.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S782
    theorem multiply (t : Int) :
        (t-7)*(t*t*t+7*(t*t)-120*t-456)=t*t*t*t-169*(t*t)+384*t+3192 := by
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.
        mul_left_comm t 7,Int.mul_left_comm t 120]
      omega
    theorem remaining (k h a : Nat) (p : 2*k+h+a=1520) :
        a=1520-2*k-h  /\  2*k+h <= 1520 := by omega
    #print axioms multiply
    #print axioms remaining
    end S782

