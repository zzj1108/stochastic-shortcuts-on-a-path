# 彼得森副本内允许的三元组

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

一个诱导彼得森副本的30条非边分成五个四点完全图。内部分离三元组恰为五个完全图中各四个面。

## I　单个彼得森副本的三元组表示

给诱导彼得森副本 C 的点标上五元集的二元子集。两个点相邻当且仅当标签不交。在宿主中一对相异非邻点只有一个共同邻点。在 C 内部这个点已由两标签并的补集给出。

一条非边的两标签交于唯一元素 i。含 i 的四个标签组成一个星，星内六对都为非边。两个星只交于一个顶点，故这五个六边集合互不相交。

## 两种独立三元组

设前两标签为 ab、ac。第三标签若不含 a，只可能是 bc。三者的标签并只有三个元素，其补集就是共同邻点。若第三标签也含 a，三标签的并含四个元素，内部不存在共同邻点。外部共同邻点又违反前两点的唯一中心。

    independent triples = 10 centered + 5 times 4 separated

所以三元组若要在 C 内同时支付三条非边，只能作用于同一个星。含两个副本点的外部三元组在 C 内恰支付一条。这一差别决定了第801篇的边界问题。

## 核验范围

Lean 用十个标号的位掩码验证每条非边的唯一星及独立三元组的分类。宿主唯一中心给出嵌入解释。

从不交邻接直接搜索每个独立三元组的共同邻点，并对每个星的六条边检查归属。

## 按五个标号复核

从不交邻接直接搜索每个独立三元组的共同邻点，并对每个星的六条边检查归属。

       label    vertices    nonedges     faces     centered
           0           4           6         4           10
           1           4           6         4           10
           2           4           6         4           10
           3           4           6         4           10
           4           4           6         4           10

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P802.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S802
    def mask (i : Fin 10) : Nat := [3,5,9,17,6,10,18,12,20,24][i.val]!
    def meet (i j : Fin 10) := mask i &&& mask j
    theorem star : forall  i j : Fin 10, i != j  ->  meet i j != 0  -> 
        meet i j = 1  \/  meet i j = 2  \/  meet i j = 4  \/ 
          meet i j = 8  \/  meet i j = 16 := by decide +kernel
    theorem splitThree : forall  i j k : Fin 10,
        i != j  ->  i != k  ->  j != k  ->  meet i j != 0  ->  meet i k != 0  ->  
        meet j k != 0  -> 
        ((meet i j &&& mask k) = 0  iff 
          (List.finRange 10).any (fun a => meet a i == 0 && meet a j == 0 && meet a
         k == 0) = true) := by decide +kernel
    #print axioms star
    #print axioms splitThree
    end S802

