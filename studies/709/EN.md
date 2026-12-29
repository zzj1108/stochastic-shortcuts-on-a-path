# Direction edges can spend only defective columns

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For a minimal odd-table cover of size below 58 the exterior direction degree sum is at most the product surplus times 59 minus the cover size.

## I   Rectangular annihilation and small covers

H marks nonedges with odd even-transport count and B is its edge count. By Studies 655 and 660 the direction matrix D is AH restricted to host edges and is symmetric for B at most 1424. Only symmetry is needed here. Take a minimal cover W of size w and complement L.

For an edge xy of D inside L, direction yx needs a crossing xi with i in W adjacent to y. The reverse shows that x also meets W. Distinct directed positions use distinct crossings since x and i determine their unique centre y.

Write c for the crossing degree of i and g for 58 minus w. If c equals g its kernel extension of Study 702 contains all W and has weight exactly 58. It contains x as well, contradicting independence from Study 708.

Only columns with c above g can pay. Their number is at most the total crossing surplus and internal edges consume additional budget. For h exterior direction edges this gives

    2h <= sum_{c>g} c <= (g+1)(B-wg)

## Scope of verification

Lean checks exclusion for intact columns and sums the column charges.

Compare crossing and defective-column budgets at different total caps.

## Direction budgets by cover size

Compare crossing and defective-column budgets at different total caps.

     w   cap    gap   surplus    available
    24   840     34        24          840
    24   842     34        26          842
    24   850     34        34          850
    24   860     34        44          860
    24   870     34        54          870
    25   840     33        15          510
    25   842     33        17          578
    25   850     33        25          850
    25   860     33        35          860
    25   870     33        45          870
    26   840     32         8          264
    26   842     32        10          330
    26   850     32        18          594
    26   860     32        28          860
    26   870     32        38          870
    27   840     31         3           96
    27   842     31         5          160
    27   850     31        13          416
    27   860     31        23          736
    27   870     31        33          870
    28   840     30         0            0
    28   842     30         2           62
    28   850     30        10          310
    28   860     30        20          620
    28   870     30        30          870
    29   842     29         1           30
    29   850     29         9          270
    29   860     29        19          570
    29   870     29        29          870

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P709.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S709
    def spend (g c : Nat) := if g < c then c else 0
    theorem charge (g c : Nat) (_p : g <= c) :
        spend g c <= (g+1)*(c-g) := by
      unfold spend
      split
      * have b := Nat.mul_le_mul_left g (show 1 <= c-g by omega)
        rw [Nat.mul_one] at b
        rw [Nat.add_mul,Nat.one_mul]; omega
      * omega
    theorem sums (g : Nat) (l : List Nat) (h : forall  c  in  l, g <= c) :
        (l.map (spend g)).sum <= (g+1)*(l.map (fun c => c-g)).sum := by
      induction l with
      | nil => simp
      | cons a t ih =>
        have q := charge g a (h a (by simp))
        have k := ih (fun c v => h c (by simp [v]))
        simp only [List.map_cons,List.sum_cons,Nat.mul_add]
        omega
    #print axioms charge
    #print axioms sums
    end S709

