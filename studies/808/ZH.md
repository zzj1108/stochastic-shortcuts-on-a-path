# 五种外点颜色为何不可能

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

最短表示至多使用四个外点。第五种颜色会迫使五元标签上出现无不动点的对合。

## I　单个彼得森副本的三元组表示

若第807篇出现五种颜色，则剩余图有十五条边，五个颜色类都是三角形。第806篇说明每个星都剩一个三边星。对元素 i，记其星中心对应标签为 ij，定义 f(i) 为 j。

任何剩余三角形都是五元标签上的三角形，因为单星剩余图没有圈。由此 i 星中连接 ij 和 ik 的剩余边只能由含 jk 的三角形闭合。这里 k 可取其余三者之一。

因此 j 星中连接 ji 和 jk 的三条边全部出现，只能以 ji 为中心。即 f(j) 等于 i。每个标签都与另一个成对，五为奇数，矛盾。

## 颜色和内部面不同

颜色类是外部三元组在副本上投下的边。颜色三角形本身可以有共同中心。排除五色不能通过要求这种三角形也分离来证明。

## 核验范围

Lean 检查极端边数和五点对合的矛盾，程序独立枚举全部指派。

每个元素指定一个不同于自身的元素。统计互指元素总数及指派数。

## 五点指派的回返数

每个元素指定一个不同于自身的元素。统计互指元素总数及指派数。

      reciprocated    assignments    unmatched
                 0            444            5
                 2            520            3
                 4             60            1

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P808.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S808
    theorem limit (c e a : Nat) (h : 3*c <= e) (u : e <= 15)
        (p : c=5  ->  e=15  ->  2*a=5) : c <= 4 := by omega
    theorem returns : forall  a : Fin 6, a.val*2 != 5 := by decide
    #print axioms limit
    #print axioms returns
    end S808

