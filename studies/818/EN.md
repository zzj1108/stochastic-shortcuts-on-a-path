# A twin contradiction for all heavy rows

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With zero directions and every active column of weight at least 58, the copy count plus the number of odd corrections reaches 142.

## II   Overlaps and odd corrections

Suppose N equal to P plus m is at most 141. Studies 648 and 656 give u at least 102. The ten-incidence reserve of Study 817 applies to all U, so u is at most N. Each odd table consumes a copy incidence or an odd correction. Thus

    29u <= B <= 30N-29m       m <= 43        t <= 21

The last cap follows from Study 817. Exterior centres receive at most thirty times the difference of N and u plus m since each remaining incidence pays for at most three pairs. The internal factorial moment I reaches twice the difference of B and h. With nonprincipal eigenvalues at most seven, Q is at most seven times u plus u squared over 65, below ten times u.

## A concave quadratic

Insert these bounds into Study 816 allowing the worst exterior correction term.

    20u >= f >= 223u-u^2-8460-86

Hence 203u less u squared is at most 8546. The concave function exceeds that cap at both endpoints of the interval from 102 to 141.

## Scope of verification

Lean derives contradiction from support, centre, second-moment and twin cut constraints.

Use the relaxed cap 43 for odd corrections and 21 for class size. Tabulate the gap between required and permitted double contacts.

## Worst twin deficit

Use the relaxed cap 43 for odd corrections and 21 for class size. Tabulate the gap between required and permitted double contacts.

      first    last     min gap       argmin
        102     105        1744          105
        106     109        1700          109
        110     113        1624          113
        114     117        1516          117
        118     121        1376          121
        122     125        1204          125
        126     129        1000          129
        130     133         764          133
        134     137         496          137
        138     141         196          141

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P818.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S818
    theorem grid : forall  u : Fin 142, 102 <= u.val  -> 
        u.val*u.val+8546 < 203*u.val := by decide +kernel
    theorem heavy (u P m B h I Q t : Nat) (x : 102 <= u) (y : u <= P+m)
        (b : 29*u <= B) (p : B <= 30*P+m)
        (a : h+30*u <= 30*(P+m)+m) (c : 2*B <= I+2*h) (d : Q <= 10*u)
        (e : 116*u+I <= u*t+u*u+Q) (f : 78*t+1160 <= 20*(P+m)+m) :
        142 <= P+m := by
      by_cases w : P+m <= 141
      * have l : m <= 43 := by omega
        have k := Nat.mul_le_mul_left u (show t <= 21 by omega)
        rw [Nat.mul_comm u 21] at k
        have r := grid <u, by omega> x
        dsimp only at r
        omega
      * omega
    #print axioms grid
    #print axioms heavy
    end S818

