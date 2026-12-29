# Reference paths at arbitrary centers and the local cost of a partner

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

We move the reference-path argument of Study 672 from a connected good core to an arbitrary vertex. Even a center incident to deviating tables can control an incoming edge using its good neighbors. This allows separate constraints at both ends of one exceptional nonedge.

## 1   The center can be exceptional

In the even branch let S be the endpoints of deviations of e from 1540 and E its complement. Write r(v) for exceptional partner count, q(v) for host degree into S and c(v) for 57 minus q(v). Use Q and G of Study 681 and write h for their edge ratio.

For distinct good neighbors z and z' of w compare QG and GQ between them. All nonedge errors vanish. In the symmetric case the outgoing ratios to these neighbors agree. In the skew case any two are opposite and three good neighbors force zero. Write the local common value as h_w.

## 2   A reference for an incoming edge

Take v in S adjacent to w with c(w) at least three and greater than r(v). Each exceptional partner u differs from w and shares at most one neighbor with w. Some good neighbor z therefore touches no partner of v. Since v differs from z and they meet through w, they are nonadjacent.

    Q(v,w)G(w,z)=G(v,w)Q(w,z)        h(v,w)=h_w

Now replace z by any good neighbor of w. The principal terms already agree, so the contributions of exceptional partners of v sum to zero. We use only that a nonzero summand needs at least one other term, with arbitrary real signs allowed.

## 3   All directions at a fixed exceptional pair

Fix an exceptional pair vu and remove its center with v from the good neighbors of u. At least 56 minus q(u) remain. For each such z let w be the common neighbor of v and z. Distinct z give distinct w or u and w would share two neighbors. Here w cannot equal u since v and u are nonadjacent.

Let C contain all points with c at most k, where k is at least two and r(v) at most k. Directions in C number at most the degree a(v) from v into C. Every remaining direction uses Section 2 and needs a partner other than u. Two distinct z cannot use the same partner since it shares at most one neighbor with u. Thus

    q(u)+r(v)+a(v) >= 57

## 4   Verification boundary

Lean proves the injection bound, the reference obstruction, sign cancellation and final counting. The program tests ordered nonedges and extra partners throughout the cubic and degree seven examples. The link to commutation is supplied by the graph argument.

## Blocking by a second partner

Enumerate ordered nonedges and other remote points in two graphs. Check direction uniqueness directly.

       d    blocked        cases
       3         1          120
       3         0          180
       7         0        23100
       7         1        63000

## Reference thresholds

The last two columns give necessary internal degrees with zero or one lost direction.

       r   minGood    no losses    one loss
       1         3           56          55
       2         3           55          54
       3         4           54          53
       4         5           53          52
       5         6           52          51
       6         7           51          50
       7         8           50          49
       8         9           49          48
       9        10           48          47
      10        11           47          46
      11        12           46          45
      12        13           45          44
      13        14           44          43
      14        15           43          42
      15        16           42          41
      16        17           41          40
      17        18           40          39
      18        19           39          38

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P684.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S684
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
     
    theorem reference (zs pool : List Nat) (block : Nat  ->  Nat)
        (nd : zs.Nodup) (large : pool.length < zs.length)
        (unique : forall  y  in  zs, forall  z  in  zs, block y = block z  ->  y=z)
         :
        not  (forall  z  in  zs, block z  in  pool) := by
      intro h
      have e := packing zs block pool nd h unique
      omega
    theorem cancel (a b c : Int) (unit : c=1  \/  c= -1)
        (law : a*c=b*c) : a=b := by
      rcases unit with h|h <;> simp [h] at law <;> omega
    theorem three (a b c : Int)
        (x : a= -b) (y : a= -c) (z : b= -c) : a=0  /\  b=0  /\  c=0 := by omega
    theorem forced (r q hit lost : Nat)
        (p : 0 < r) (s : 57 <= q+1+hit+lost)
        (m : hit <= r-1) : 57 <= q+r+lost := by omega
    #print axioms packing
    #print axioms reference
    #print axioms cancel
    #print axioms three
    #print axioms forced
    end S684

