# 最大度的反向约束与十九点奇表覆盖

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

若奇表图至多720条边，则任意连续删除最大度点的过程都会在十九步内删光所有边。证明对第十九层反复收紧预算，无需对原图作回溯搜索。

## 1　同一尾层给出多个下界

假设十九步后仍有 t 条边，最大度为 L。第676篇给出 t 至多256，前两次删除损失各至少26。由于取诱导子图不会增加任何剩余度，每次实际删除损失至少 L。故

    L <= t       t+52+17L <= 720       t+19L <= 720

这些限制来自同一串删除。不能把不同选择得到的尾层最大度混合使用。以下始终固定任意一串实际选择。

## 2　尾层的可行域

距离参数为39。若支撑大小不足三倍距离的一半，则第675篇给出二倍 L 至少39，且 L 乘39减 L 的差至多 t。若支撑至少59点，最小度 d 和最轻邻点度 l 满足

    1 <= d <= l <= L      d(59-d+l) <= 2t      (39-d)_+(39-l)_+ + l <= 2t

给出 t 的任一上限 c，即可试验两类条件能否在 L 小于 k 时成立。若都不能，第一节反向给出新的上限。

    t <= 720 - 2 max(26,k) - 17k

## 3　八次推断消去非空尾层

以下两行上下对应，分别是使用的上限与强制的最大度下界。

    c      256    243    226    207    188    150    112     74
    k       25     26     27     28     30     32     34     37

第一轮利用前两次至少26的额外信息。后面各轮仅用十九次损失均不小于尾层最大度。末轮迫使 t 至多17，却要求至少有37条边关联一个点，矛盾。

故所选至多十九个点覆盖奇表图。若提前停止，则直接使用已选点。这个覆盖目前只针对奇表图，方向矩阵还需要独立检查。

## 4　两种核验顺序

Lean 用一个析取式记录支撑分类，在不预设实际 t 的情形下串联所有上限并导出矛盾。程序先依次求下界，又固定 L 逐一反算可用预算。因二十倍 L 至多720，反算只需一至36。

## 反向收紧的全部步骤

每轮只改第十九层的边数上限。末列为新上限减必要最大度。

      cap  short   long     d  floor   next   slack
      256     31     25     5     25    243     218
      243     32     26     4     26    226     200
      226     32     27     4     27    207     180
      207     33     28     4     28    188     160
      188     34     30     1     30    150     120
      150     35     32     1     32    112      80
      112     36     34     1     34     74      40
       74     37     37     1     37     17     -20

## 固定末次最大度的逆向复查

另对所有可能的末次最大度作穷举。表中列出靠近边界的部分。

      L     cap   short    long     gap
     18     256      31      25       7
     19     256      31      25       6
     20     256      31      25       5
     21     256      31      25       4
     22     256      31      25       3
     23     256      31      25       2
     24     256      31      25       1
     25     243      32      26       1
     26     226      32      27       1
     27     207      33      28       1
     28     188      34      30       2
     29     169      35      31       2
     30     150      35      32       2
     31     131      36      33       2
     32     112      36      34       2
     33      93      37      35       2
     34      74      37      37       3
     35      55      38      38       3
     36      36      39      39       3

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P677.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S677
    def row (g t k : Nat) : Bool := decide (forall  i : Fin k,
      let l := i.val
      (2*l < g  \/  t < l*(g-l))  /\ 
      forall  j : Fin k, let d := j.val+1
        l < d  \/  2*t < d*((3*g+1)/2-d+l)  \/  2*t < (g-d)*(g-l)+l)
    theorem floorShort (g t k L : Nat) (h : row g t k = true)
        (a : g <= 2*L) (b : L*(g-L) <= t) : k <= L := by
      apply Nat.le_of_not_gt
      intro u
      unfold row at h
      have w := (of_decide_eq_true h <L,u>).1
      change 2*L < g  \/  t < L*(g-L) at w
      omega
    theorem floorLong (g t k d l L : Nat) (h : row g t k = true)
        (a : 0 < d) (b : d <= l) (c : l <= L)
        (e : d*((3*g+1)/2-d+l) <= 2*t)
        (f : (g-d)*(g-l)+l <= 2*t) : k <= L := by
      apply Nat.le_of_not_gt
      intro u
      unfold row at h
      have w := (of_decide_eq_true h <l,by omega>).2 <d-1,by omega>
      change l < d-1+1  \/  2*t < (d-1+1)*((3*g+1)/2-(d-1+1)+l)  \/ 
        2*t < (g-(d-1+1))*(g-l)+l at w
      rw [Nat.sub_add_cancel a] at w
      omega
     
    def meets (t L : Nat) : Prop :=
      (39 <= 2*L  /\  L*(39-L) <= t)  \/ 
      exists  d l : Nat, 0 < d  /\  d <= l  /\  l <= L  /\ 
        d*(59-d+l) <= 2*t  /\  (39-d)*(39-l)+l <= 2*t
    theorem extract (t L k : Nat) (a : meets t L) (cap : Nat)
        (u : t <= cap) (h : row 39 cap k=true) : k <= L := by
      rcases a with <x,y> | <d,l,x,y,z,p,q>
      * exact floorShort 39 cap k L h x (by omega)
      * apply floorLong 39 cap k d l L h x y z
        * change d*(59-d+l) <= 2*cap
          omega
        * omega
    theorem at256 : row 39 256 25 = true := by decide +kernel
    theorem at243 : row 39 243 26 = true := by decide +kernel
    theorem at226 : row 39 226 27 = true := by decide +kernel
    theorem at207 : row 39 207 28 = true := by decide +kernel
    theorem at188 : row 39 188 30 = true := by decide +kernel
    theorem at150 : row 39 150 32 = true := by decide +kernel
    theorem at112 : row 39 112 34 = true := by decide +kernel
    theorem at74 : row 39 74 37 = true := by decide +kernel
    theorem finish (t L : Nat) (init : t <= 256)
        (edge : L <= t) (two : t+52+17*L <= 720)
        (allSteps : t+19*L <= 720) (a : meets t L) : False := by
      have h256 := extract t L 25 a 256 (by omega) at256
      have h243 := extract t L 26 a 243 (by omega) at243
      have h226 := extract t L 27 a 226 (by omega) at226
      have h207 := extract t L 28 a 207 (by omega) at207
      have h188 := extract t L 30 a 188 (by omega) at188
      have h150 := extract t L 32 a 150 (by omega) at150
      have h112 := extract t L 34 a 112 (by omega) at112
      have h74 := extract t L 37 a 74 (by omega) at74
      omega
    #print axioms floorShort
    #print axioms floorLong
    #print axioms extract
    #print axioms at256
    #print axioms at243
    #print axioms at226
    #print axioms at207
    #print axioms at188
    #print axioms at150
    #print axioms at112
    #print axioms at74
    #print axioms finish
    end S677

