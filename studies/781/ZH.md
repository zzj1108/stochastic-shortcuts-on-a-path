# 全偶表的剩余谱与整数子空间

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

把赋号邻接的核特征值移走后，剩余空间仍有整系数表示，其模二核维数可由特征多项式精确读出。

## IV　全偶表的谱约束

设所有表的 e 偶，取第681篇恢复的实赋号邻接 G。在本篇至第789篇的混合谱分析中假设 G 对称。模二后 G 即原图邻接 A。第670篇给

    chi_G(t) mod 2 = t^1520 (t+1)^1730
    A^2+A=J           A(A+I)^2=0

第二式利用 AJ 等于 J。特别地，若 A 平方消去某向量，则 A 本身已将它消去，因为 A 三次方等于 A。对任意不变子空间同样成立，故零根没有更高阶的广义向量。

## 选择能模二嵌入的格

对有理 G 不变子空间 U，取所有整数点 L。清分母可见 L 张成 U。若整数向量二倍在 L，则自身也在 L，故 L 除以二倍 L 的商嵌入全空间模二约化。取 L 的整数基，G 的限制矩阵仍整。

所以限制矩阵模二的零根代数重数正是其零空间维数。这里只对零根使用恒等式，一根可能仍有二阶块。

## 核验范围

Lean 检查二元算子关系下的核稳定步骤。格基构造与特征多项式分解在正文。

穷举全部三阶二元矩阵，按算子恒等式筛选并用迭代核作直接比较。

## 核维数与代数重数

穷举全部三阶二元矩阵，按算子恒等式筛选并用迭代核作直接比较。

     dimension    nullity      matrices   growing kernels
             3          0            22               0
             3          1           112               0
             3          2            28               0
             3          3             1               0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P781.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S781
    theorem stable {\u03b1 : Type} (T : \u03b1  ->  \u03b1) (o : \u03b1) (a : T 
        o=o)
        (h : forall  x, T (T (T x))=T x) (x : \u03b1) (e : T (T x)=o) :
        T x=o := by rw [<- h x,e,a]
    theorem step {\u03b1 : Type} (T : \u03b1  ->  \u03b1) (o : \u03b1) (a : T o=o)
        (h : forall  x, T (T (T x))=T x) (x : \u03b1) : T (T x)=o  iff  T x=o :=
      <stable T o a h x,fun p => by rw [p,a]>
    #print axioms stable
    #print axioms step
    end S781

