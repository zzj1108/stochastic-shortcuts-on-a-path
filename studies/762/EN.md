# Excluding direction edges outside the same cover

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

The vertex set of Study 761 also covers the direction graph. This time order the endpoints by zero-row counts, independently of odd degrees.

## II   Covering both graphs

Take R at most 2412 with symmetric D. For an uncovered direction edge xy suppose z(x) at most z(y) and put z equal to z(x). Study 759 gives odd degree k at x at least d plus z minus one. Study 757 applies since d is at most ten and k at most d plus 54.

    R >= 3306-57d-58z+2dz+(1+z)k
    R >= 3305-56d+z(3d-58)+z^2

The direction edge requires even d from two to ten. Taking integers nearest the quadratic vertex gives at least 2490 in every case, ruling out the assumption.

## Distinguishing the two arguments

An odd pair uses cancellation to limit capacity at the other end. A direction uses replication to impose load there. The shared cover permits both arguments even though directions are host edges and odd pairs are nonedges.

## Scope of verification

Lean checks monotone substitution and the finite lower bound over directions and zero counts.

Enumerate one endpoint degree with a lower limit from the opposite zero count and compare before and after substitution.

## Directional minima

Enumerate one endpoint degree with a lower limit from the opposite zero count and compare before and after substitution.

       d     lower     actual     k      z
       2      2517       2518     26     25
       4      2552       2552     26     23
       6      2569       2570     24     19
       8      2568       2568     24     17
      10      2549       2550     22     13
      12      2512       2512     22     11
      14      2457       2458     20      7

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P762.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S762
    theorem grid : forall  i : Fin 5, forall  j : Fin 58,
        let d := 2+2*i.val
        let z := j.val
        2490+56*d+58*z <= 3305+z*(3*d+z) := by decide +kernel
    theorem push (k d z R : Nat) (h : d+z <= k+1)
        (p : 3306+k+z*(k+2*d) <= R+57*d+58*z) :
        3305+z*(3*d+z) <= R+56*d+58*z := by
      have t := Nat.mul_le_mul_left z h
      simp only [Nat.mul_add, Nat.mul_left_comm z 2, Nat.mul_left_comm z 3] at p t 
        |-
      omega
    #print axioms grid
    #print axioms push
    end S762

