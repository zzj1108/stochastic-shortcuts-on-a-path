# Vertex covers and disjoint entries of a quartic residual

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the even branch choose any actual edge ratio h for symmetric adjacency, or zero for skew adjacency. After subtracting h times signed adjacency from the quartic residual, its support graph has vertex cover number at least 614 and contains at least 409 disjoint entries.

## 1   Only four spectral budgets remain

Use G and Q of Study 681 and put R equal to Q minus hG. Both choices give real symmetric R with zero diagonal. In the skew case even dimensions of positive Gram eigenspaces in Study 667 give the quartet budget. In the symmetric case take

    p_h(t)=t^4-169t^2-ht+3192

Irreducibility again gives quartets. For reducible cases Study 668 leaves eight possible integer roots up to simultaneous sign reversal. Study 681 gives divisibility of h by four regardless of the deviation count. This leaves roots one, three and seven with ratios 3024, 584 and negative 384.

## 2   Auditable integer costs

Let r denote rank. The quartet count z satisfies the first line below. For roots one and three the irreducible cubic quotient has nonreal roots and only the integer multiplicity m can contribute. Root seven allows k cubic families as well. Substitution in the square trace certificates of Study 669 gives

    r+4z=3250       31418z <= 14355250
    r+m=3250        40043584m <= 65646672000
    r+m=3250        30206016m <= 57015504000
    r+m+3k=3250     1653796m+4964178k <= 3346622500

The smallest guarantee is 1227 dimensions. These joint integer constraints require no prior localization of the residual.

## 3   Two combinatorial readings

If c vertices cover the support graph of R, keep those rows first. All remaining rows are supported on the corresponding c columns. Rank is at most twice c and c is at least 614. Support includes both deviating nonedges and host edges with mismatched ratios.

A symmetric matrix has a nonzero principal minor of order r. The relevant characteristic coefficient sums these minors and equals the product of the nonzero eigenvalues up to sign. Select a nonzero permutation term. Zero diagonal excludes singletons. A cycle of length l supplies the floor of half l disjoint entries, at least a third of l. The resulting matching has size at least 409.

## 4   Verification scope

Lean unifies the four multiplicity budgets and sums over cycle lists. The program optimizes each case and independently checks cycle costs up to order 3250. Principal minor existence and spectral classification use the text and preceding studies. The matching need not consist entirely of nonedges.

## Four multiplicity budgets

The last two columns use rank and zero diagonal without copy counts.

    case       null   rank   cover    match
    packet     1824   1426     713      476
    one        1639   1611     806      537
    three      1887   1363     682      455
    seven      2023   1227     614      409

## Minimum matching from permutation cycles

Minimize over allowed cycle lengths and display values near the rank floor.

     order    min match
      1219          407
      1220          407
      1221          407
      1222          408
      1223          408
      1224          408
      1225          409
      1226          409
      1227          409
      1228          410
      1229          410
      1230          410
      1231          411
      1232          411
      1233          411
      1234          412
      1235          412

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P683.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S683
    inductive Packet (r : Nat) : Prop where
      | full (z : Nat) (a : r+4*z=3250) (b : 31418*z <= 14355250)
      | one (m : Nat) (a : m+r=3250) (b : 40043584*m <= 65646672000)
      | three (m : Nat) (a : m+r=3250) (b : 30206016*m <= 57015504000)
      | seven (m k : Nat) (a : m+3*k+r=3250)
          (b : 1653796*m+4964178*k <= 3346622500)
    theorem rankFloor (r : Nat) (h : Packet r) : 1227 <= r := by
      cases h <;> omega
    theorem cover (r c : Nat) (h : Packet r) (e : r <= 2*c) : 614 <= c := by
      have a := rankFloor r h
      omega
    theorem matching (r m : Nat) (h : Packet r) (a : r <= 3*m) : 409 <= m := by
      have b := rankFloor r h
      omega
    theorem cycleCost (l : Nat) (a : 2 <= l) : l <= 3*(l/2) := by omega
    theorem combine (L : List Nat) (h : forall  x  in  L, 2 <= x) :
        L.sum <= 3*(L.map (fun x => x/2)).sum := by
      induction L with
      | nil => simp
      | cons x t ih =>
        have a := cycleCost x (h x (by simp))
        have b := ih (fun y m => h y (by simp [m]))
        simp only [List.map_cons,List.sum_cons]
        omega
    #print axioms rankFloor
    #print axioms cover
    #print axioms matching
    #print axioms cycleCost
    #print axioms combine
    end S683

