# Equality and stability in the cover product

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

The surplus over the cover product splits into three exact terms. This yields equality classification and a coincidence test for intact rows on short supports.

## I   Rectangular annihilation and small covers

Let W be the heavy side of Study 704 of size w and L the light side. Kernel word K_i from Study 702 weighs g plus r_i and omits a_i coordinates of W. Let e count internal edges of W. Counting crossings gives

    t-w(g-w) = e + sum_i r_i + sum_i a_i

A row with both defects zero is intact. A surplus s leaves at least w minus s intact rows. Two such rows read one throughout W and so are nonadjacent in J.

## What equality implies

Equality requires minimum-weight words containing W. Conversely choose such a family and use Study 702 to form J. Heavy degrees are exactly g minus w and exterior degrees at most w, recovering the heavy side. Distinct words can differ on L, so completeness across the cut is not automatic.

If L has s active positions, each intact row has g minus w ones there. Distinct intact rows have distance at least g. Thus twice s below three times g minus twice w forces identical intact rows. Each selected exterior coordinate then occurs in every intact row.

## Scope of verification

Lean checks per-row splitting, summation and the repetition estimate.

At 840 edges compute possible damage and guaranteed intact rows for each heavy size.

## Surplus and intact rows

At 840 edges compute possible damage and guaranteed intact rows for each heavy size.

      w   minimum    surplus    intact
      1        57        783         0
      2       112        728         0
      3       165        675         0
      4       216        624         0
      5       265        575         0
      6       312        528         0
      7       357        483         0
      8       400        440         0
      9       441        399         0
     10       480        360         0
     11       517        323         0
     12       552        288         0
     13       585        255         0
     14       616        224         0
     15       645        195         0
     16       672        168         0
     17       697        143         0
     18       720        120         0
     19       741         99         0
     20       760         80         0
     21       777         63         0
     22       792         48         0
     23       805         35         0
     24       816         24         0
     25       825         15        10
     26       832          8        18
     27       837          3        24
     28       840          0        28

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P706.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S706
    theorem row (w g r a i c : Nat) (w0 : w <= g)
        (h : i+c=g+r) (q : i+a=w) : c=g-w+r+a := by omega
    theorem add (xs : List Nat) (b : Nat) :
        (xs.map (fun x => b+x)).sum = xs.length*b+xs.sum := by
      induction xs with
      | nil => simp
      | cons a t ih => simp only [List.map_cons,List.sum_cons,List.length_cons,
          Nat.succ_mul,ih]; omega
    theorem coincide (g w s d : Nat) (h : 2*s+2*w < 3*g)
        (u : 2*(g-w)+d <= 2*s) (p : d=0  \/  g <= d) : d=0 := by omega
    #print axioms row
    #print axioms add
    #print axioms coincide
    end S706

