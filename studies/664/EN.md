# From repeated readings to support on host edges

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

The recovered matrix S of Study 663 initially allows arbitrary directions. Repeated readings of a row force support on host edges and eliminate the entire cross block of the direction graph for common covers of size at most 29. The key parity holds separately in each direction.

## 1   Directions and groups

In a degree 57 diameter two Moore graph let H record parity of even transport counts and D be AH restricted to host edges. Assume D is symmetric and W covers both graphs with size w at most 29. Write L for its complement. All matrices are binary.

    B=A[L,W]    E=D[L,W]    T=H[L,W]    X=T+E+A[L,L]E=BS

Fix a cover point i and an exterior vertex y adjacent only to i in the cover. Its D row can use only i and is even, hence vanishes. Symmetry of D gives for every neighbor a

    sum_{k in N(a) cap W} T(y,k) = D(a,y) = 0

Partition W minus i by the unique intermediate vertex on paths from y. Row T is even in each group. In the product every exterior neighbor a contributes only in its group, with even E row since D has no internal L edges. No term uses i, by triangle exclusion and host nonedge support of H.

## 2   How many companions does one entry require?

Recovery identifies row y of X with row i of S. Thus S has zero diagonal and even rows. Suppose this row selects j nonadjacent to i. For every such y the unique common neighbor a joins y to j and differs from i. The same group must contain another selected point k.

Distinct choices of y cannot reuse k. First j and k determine a uniquely. Then i and a meet through y and so determine y uniquely. This gives an injection from private neighbors into the remaining cover points.

    58-w <= number of private neighbors <= w-2

This requires w at least 30. Hence S uses only host edges in the stated range. At the threshold the argument only forces exhaustion of all companions.

## 3   Substitution on the cross block

If x belongs to L and is adjacent to i, the corresponding T entry vanishes. Both BS and the exterior adjacency block times E vanish there because a contribution would give a two-step walk from x to i. Recovery forces the E entry to vanish. E already vanishes on host nonedges.

    E=0       T=BS       D[W,W]=S+S^t

The last equality and the even rows of D also give even columns of S. This column condition removes all-ones terms in the next bilateral multiplication by A.

## 4   Verification

Lean proves the injection bound by list erasure and combines both uniqueness statements into the obstruction. The group parity and triangle argument are in the text. The program fixes a root in degree three and seven examples and enumerates covers including the equality threshold to check nonreuse.

## Complete cover enumeration at a fixed root

Fix vertex zero and vary the cover and marked nonneighbor. Hits count partners.

      d    w      Y   hits      cases
      3    2      2      0          6
      3    3      1      0         24
      3    3      1      1         12
      3    3      2      0         12
      7    2      6      0         42
      7    3      5      0        504
      7    3      5      1       1260
      7    3      6      0        252
      7    4      4      0       5670
      7    4      4      1      15120
      7    4      4      2      10080
      7    4      5      0       3276
      7    4      5      1      10080
      7    4      5      2       2520
      7    4      6      0        630
      7    5      3      0      53760
      7    5      3      1     120960
      7    5      3      2      90720
      7    5      3      3      22680
      7    5      4      0      45360
      7    5      4      1     151200
      7    5      4      2     143640
      7    5      4      3      30240
      7    5      5      0       9072
      7    5      5      1      35280
      7    5      5      2      20160
      7    5      5      3       2520
      7    5      6      0        840

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P664.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S664
    theorem packing (ys : List Nat) (f : Nat  ->  Nat) (pool : List Nat)
        (nd : ys.Nodup) (mem : forall  y  in  ys, f y  in  pool)
        (unique : forall  y  in  ys, forall  z  in  ys, f y = f z  ->  y = z) :
        ys.length <= pool.length := by
      induction ys generalizing pool with
      | nil => simp
      | cons x t ih =>
        obtain <hx,ht> := List.nodup_cons.mp nd
        have m := mem x (by simp)
        have sm : forall  y  in  t, f y  in  pool.erase (f x) := by
          intro y hy
          have hy' : y  in  x::t := by simp [hy]
          have ne : f y != f x := by
            intro a
            have e := unique y hy' x (by simp) a
            exact hx (e \u25b8 hy)
          exact (List.mem_erase_of_ne ne).mpr (mem y hy')
        have l := ih _ ht sm (fun y a z b => unique y (by simp [a]) z (by simp 
        [b]))
        rw [List.length_erase_of_mem m] at l
        have pos : 0 < pool.length := List.length_pos_of_mem m
        simp only [List.length_cons]
        omega
     
    theorem obstruction (ys pool : List Nat) (w : Nat) (f a : Nat  ->  Nat)
        (nd : ys.Nodup) (mem : forall  y  in  ys, f y  in  pool)
        (u : forall  y  in  ys, forall  z  in  ys, f y = f z  ->  a y = a z)
        (v : forall  y  in  ys, forall  z  in  ys, a y = a z  ->  y = z)
        (large : 58 <= ys.length+w) (small : pool.length+2 <= w)
        (cap : w <= 29) : False := by
      have e := packing ys f pool nd mem (fun y h z k t => v y h z k (u y h z k t))
      omega
     
    theorem cross (t e a b : Bool) (eq : (t ^^ e ^^ a) = b)
        (h : t = false) (k : a = false) (l : b = false) : e = false := by
      simpa [h,k,l] using eq
    #print axioms packing
    #print axioms obstruction
    #print axioms cross
    end S664

