# Feedback from terminal degree and a 28-vertex cover

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

If the odd-table count of a degree-57 Moore graph is at most 820, at most 28 greedy maximum-degree choices cover all odd tables. We propagate a terminal constraint backwards to every earlier state. A forward budget by itself leaves capacity for 98 edges.

## 1   A state independent of tie breaking

Write H for the odd-table graph. Suppose an edge survives 28 maximum-degree deletions. After i deletions let t_i and L_i be remaining edge count and maximum degree. Ties are arbitrary. Deletion can only lower degrees on surviving vertices, so terminal maximum m bounds every earlier maximum from below.

    t_0 <= 820     t_(i+1) + L_i = t_i      1 <= m=L_28 <= t_28
    L_i >= m       29m <= 820

The last inequality also follows by adding 28 losses and the terminal count.

## 2   A conditional charge

Given an upper bound u for t_i set g equal to 58 minus i. Use the following integer quotient for F when four times u is below the square of g and zero otherwise. A loose upper bound thus cannot trigger Study 692 outside its domain.

    F(g,u) = floor((g(g-1)+g-3-2u)/(g-2))
    U_0=820    U_(i+1)=max(0,U_i-max(m,F(58-i,U_i)))

In the active range the linear bound of Study 692 at the actual count is at least as strong as at the upper bound. The denominator is positive and adding one less than it implements ceiling division. Every loss is at least the greater of the two bounds, proving by induction that t_i never exceeds U_i.

## 3   Terminal compatibility

A genuine m must satisfy the following test. Starting with a uniform floor of zero gives capacity 98 and hence m at least 25. Feeding in 25, 26, 27 and 28 gives capacities 83, 68, 50 and 28, requiring at least 26, 27, 28 and 30 respectively. The last conflicts with m at most 28.

    F(30,U_28) <= m <= U_28

The algorithm therefore stops early or leaves no edges after the 28th deletion. The deleted set is a cover. No cover for the direction graph has yet been proved.

## 4   Two checks

Lean proves propagation for arbitrary state functions and eliminates all terminal degrees. Independently the program checks that the numerical test admits a state at initial count 821. This locates the limit of the test. Parity still constrains odd-table counts.

## Eliminating each terminal degree

A terminal degree must fit capacity and meet its last degree bound.

        m      cap      fee      failure
        1       98       25      degree
        2       98       25      degree
        3       98       25      degree
        4       98       25      degree
        5       98       25      degree
        6       98       25      degree
        7       98       25      degree
        8       98       25      degree
        9       98       25      degree
       10       98       25      degree
       11       98       25      degree
       12       98       25      degree
       13       98       25      degree
       14       98       25      degree
       15       98       25      degree
       16       98       25      degree
       17       98       25      degree
       18       98       25      degree
       19       98       25      degree
       20       98       25      degree
       21       98       25      degree
       22       98       25      degree
       23       98       25      degree
       24       95       25      degree
       25       83       26      degree
       26       68       27      degree
       27       50       28      degree
       28       28       30      degree
       29        5       31      capacity

## Trajectories with feedback

Columns bound the remaining edges for different monotonicity floors.

       i   g      0     25     26     27     28     29
       0  58    820    820    820    820    820    820
       1  57    790    790    790    790    790    790
       2  56    760    760    760    760    760    760
       3  55    731    731    731    731    731    731
       4  54    702    702    702    702    702    702
       5  53    673    673    673    673    673    673
       6  52    645    645    645    645    645    644
       7  51    617    617    617    617    617    615
       8  50    590    590    590    590    589    586
       9  49    563    563    563    563    561    557
      10  48    536    536    536    536    533    528
      11  47    510    510    510    509    505    499
      12  46    484    484    484    482    477    470
      13  45    458    458    458    455    449    441
      14  44    433    433    432    428    421    412
      15  43    408    408    406    401    393    383
      16  42    383    383    380    374    365    354
      17  41    359    358    354    347    337    325
      18  40    335    333    328    320    309    296
      19  39    311    308    302    293    281    267
      20  38    287    283    276    266    253    238
      21  37    263    258    250    239    225    209
      22  36    239    233    224    212    197    180
      23  35    216    208    198    185    169    151
      24  34    193    183    172    158    141    122
      25  33    170    158    146    131    113     93
      26  32    146    133    120    104     85     64
      27  31    122    108     94     77     57     35
      28  30     98     83     68     50     28      5

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P693.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S693
    def fee (g u : Nat) :=
      if 4*u < g*g then (g*(g-1)+(g-3)-2*u)/(g-2) else 0
    def cap (m : Nat) : Nat  ->  Nat
     | 0 => 820
     | i+1 => let u := cap m i
              u - max m (fee (58-i) u)
    theorem cost (g t u L : Nat) (p : 3 <= g) (h : t <= u)
        (e : 4*t < g*g  ->  g*(g-1) <= 2*t+(g-2)*L) :
        fee g u <= L := by
      unfold fee
      split
      * apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < g-2)).mpr
        rw [Nat.succ_mul L,Nat.mul_comm L]
        have k := e (by omega)
        omega
      * omega
    def Run (t L : Nat  ->  Nat) : Prop :=
      t 0 <= 820  /\  0 < L 28  /\  L 28 <= t 28  /\ 
      (forall  i, i < 28  ->  t (i+1)+L i = t i  /\  L 28 <= L i)  /\ 
      (forall  i, i <= 28  ->  let g := 58-i
                     4*t i < g*g  ->  g*(g-1) <= 2*t i+(g-2)*L i)
    theorem track (t L : Nat  ->  Nat) (r : Run t L) (m : Nat) (b : m <= L 28)
        (i : Nat) (h : i <= 28) : t i <= cap m i := by
      induction i with
      | zero => exact r.1
      | succ i ih =>
        have u := ih (by omega)
        obtain <a,c> := r.2.2.2.1 i (by omega)
        have q := cost (58-i) _ _ _ (by omega) u (r.2.2.2.2 i (by omega))
        rw [cap]
        omega
    theorem cert : forall  m : Fin 29, cap m.val 28 < m.val  \/ 
        m.val < fee 30 (cap m.val 28) := by decide +kernel
    theorem stop (t L : Nat  ->  Nat) (r : Run t L) : False := by
      have v := r.2.2.1
      have z : L 28 < 29 := by
        apply Nat.lt_of_not_ge
        intro h
        have y := track t L r 29 (by omega) 28 (by omega)
        have e : cap 29 28 < 29 := by decide +kernel
        omega
      have a := track t L r (L 28) (by omega) 28 (by omega)
      have d := cost 30 _ _ _ (by omega) a (r.2.2.2.2 28 (by omega))
      have w : cap (L 28) 28 < L 28  \/  L 28 < fee 30 (cap (L 28) 28) :=
        cert <_,z>
      omega
    #print axioms cost
    #print axioms track
    #print axioms cert
    #print axioms stop
    end S693

