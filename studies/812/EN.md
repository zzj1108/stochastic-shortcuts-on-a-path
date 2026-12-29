# Local stability under missing demands

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

If r edges are missing from full demand inside a copy, at least twenty less r triples meet it in two or three vertices. At least ten less r meet it in exactly two.

## II   Overlaps and odd corrections

Read the boundary of any separated family U on the thirty nonedges of C. First record only the number r of absent demands, independently of whether they arise from overlaps with other copies. Let i and x count triples with three and two vertices in C respectively.

Fix the internal faces at one star. Write R for the residual set against full demand. At most the local erasure count of its edges can change. Each unchanged gap still needs one exterior triple. Sum the star inequalities of Study 805 to obtain

    i+x+r >= 20       x+r >= 10

No vanishing condition outside the copy is used. Choosing one face and erasing its three residual edges attains the star version of the first bound, so the unit deduction can be necessary.

## Scope of verification

Lean proves the perturbed star charge and aggregation. Computations check worst placements.

On one four-point star group by erased edge count and enumerate internal face sets to find the range of optimal costs.

## Adversarial erasures

On one four-point star group by erased edge count and enumerate internal face sets to find the range of optimal costs.

     erased    minimum    maximum   min external
          0          4          4              2
          1          3          3              1
          2          2          2              0
          3          1          3              0
          4          2          2              1
          5          1          1              1
          6          0          0              0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P812.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S812
    theorem star (i x r n : Nat) (a : 2 <= n) (b : 4 <= i+n)
        (c : n <= x+r) : 4 <= i+x+r  /\  2 <= x+r := by omega
    theorem sumFive (L : List Nat) (c : Nat) (p : forall  a  in  L, c <= a) :
        c*L.length <= L.sum := by
      induction L with
      | nil => simp
      | cons i t ih =>
        have a := p i (by simp)
        have b := ih (fun j m => p j (by simp [m]))
        simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
        omega
    #print axioms star
    #print axioms sumFive
    end S812

