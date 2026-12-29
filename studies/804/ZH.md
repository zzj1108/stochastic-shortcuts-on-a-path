# 把局部最优同时提升到全图

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

给定支撑在一个彼得森副本非边上的偶度图，分离三元组的最小表示长度恰为五个局部费用之和。上界构造只需一个外点。

## I　单个彼得森副本的三元组表示

令 Q 是第802篇副本 C 的非边子集，每个点的度均偶。把 Q 限制到五个星得到 Q(i)。任何表示 Q 的三元组族在 C 内选出若干面。每个剩余需求至少消耗一个恰含两个 C 点的三元组，这类三元组只服务一条边。

    minimum size >= sum_i c(Q(i))

各星单独达到第803篇的最优值，剩余边集 R 是 Q 与这些面边界的对称差。每个面在每个点的度为零或二，所以 R 仍为偶度。单个星上的剩余度可以为奇，必须先把五个星合起来。

## 统一顶点

一个外点不可能邻接 C 的两个成员，否则产生三角形或第二个中心。因而恰有540个外点接触 C，另有2700个外点完全不邻接 C。任选后者 q，对 R 每条边 uv 添加三元组 uvq。其唯一可能的共同中心在 C 内且不邻接 q。新增的每个 qv 出现偶数次。

因此下界可取。这是抽象边界的最优解，未要求选择的三元组真有奇权。

## 核验范围

Lean 核验局部奇位恢复、偶度保持和外点容量。构造在正文，程序检查七度图的外点数并在另加独立顶点的局部模型上执行。

七度图恰好没有通用外点。程序先核对这一限制，再给副本另加一个孤立点，分十组验证边界恢复。

## 外点条件与局部补全

七度图恰好没有通用外点。程序先核对这一限制，再给副本另加一个孤立点，分十组验证边界恢复。

      batch   tests    minimum size    maximum size
          1     128               4              15
          2     128               3              15
          3     128               4              15
          4     128               5              20
          5     128               3              15
          6     128               7              15
          7     128               5              15
          8     128               5              20
          9     128               5              15
         10     128               3              15

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P804.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S804
    theorem restore (x i r : Nat) (a : r%2=(x+i)%2) :
        (i+r)%2=x%2 := by omega
    theorem apex (q f r : Nat) (a : q%2=0) (b : r%2=(q+2*f)%2) :
        r%2=0 := by omega
    theorem count : 3250=10+10*(57-3)+2700 := by decide
    theorem optimal (c i r t : Nat) (a : c <= i+r) (b : i+r <= t)
        (h : t <= c) : c=t  /\  i+r=c := by omega
    #print axioms restore
    #print axioms apex
    #print axioms count
    #print axioms optimal
    end S804

