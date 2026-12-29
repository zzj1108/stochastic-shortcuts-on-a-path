# Backward constraints on maximum degree and a nineteen-point cover

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

If the odd-table graph has at most 720 edges, every successive maximum-degree deletion removes all edges within nineteen steps. The proof repeatedly tightens the terminal budget without backtracking through the host graph.

## 1   One terminal layer gives multiple bounds

Suppose t edges remain after nineteen steps with maximum degree L. Study 676 gives t at most 256 and each of the first two losses at least 26. Passing to an induced subgraph increases no remaining degree, so each actual loss was at least L. Hence

    L <= t       t+52+17L <= 720       t+19L <= 720

These restrictions come from one sequence of deletions. Terminal degrees obtained from different choices must not be mixed. Fix an arbitrary actual sequence throughout.

## 2   Feasibility at the terminal layer

The distance parameter is 39. For support smaller than three halves of the distance, Study 675 gives twice L at least 39 and L times the difference of 39 and L at most t. For support of at least 59 vertices the minimum degree d and lightest neighbor degree l satisfy

    1 <= d <= l <= L      d(59-d+l) <= 2t      (39-d)_+(39-l)_+ + l <= 2t

Given any ceiling c for t we test both alternatives for L below k. If neither holds, Section 1 gives a new ceiling in the reverse direction.

    t <= 720 - 2 max(26,k) - 17k

## 3   Eight inferences exclude a nonempty end

The aligned rows give each ceiling and its forced maximum-degree floor.

    c      256    243    226    207    188    150    112     74
    k       25     26     27     28     30     32     34     37

The first round uses the extra information that the first two losses were at least 26. Later rounds use only that every loss was at least the terminal maximum degree. The last round forces t at most 17 while at least 37 edges meet a vertex, a contradiction.

The selected at most nineteen vertices cover the odd-table graph. If deletion stops early simply use the selected vertices. This covers the odd-table graph alone and the direction matrix still requires a separate check.

## 4   Two verification orders

Lean records the support alternatives as a disjunction and chains all ceilings to contradiction without specifying the actual t. The program first derives degree floors, then fixes each L and independently computes its available budget. Since twenty times L is at most 720 only one through 36 are needed.

## All backward tightening steps

Only the terminal budget changes. The final column subtracts the required degree from the new ceiling.

      cap  short   long     d  floor   next   slack
      256     31     25     5     25    243     218
      243     32     26     4     26    226     200
      226     32     27     4     27    207     180
      207     33     28     4     28    188     160
      188     34     30     1     30    150     120
      150     35     32     1     32    112      80
      112     36     34     1     34     74      40
       74     37     37     1     37     17     -20

## Reverse check at fixed terminal maximum degree

Independently enumerate every possible terminal maximum degree. Rows near the boundary are shown.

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

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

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

