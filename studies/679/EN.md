# Closure of Petersen intersections and the bound 322 in the even branch

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the branch where all e are even we prove that ten times the copy count P plus eight times the correction count d is at least 3220. Under per-table balance this branch therefore requires 322 copies or more. An active vertex without corrections needs four distinct copies and a boundary row needs twice that incidence budget.

## 1   Remote points shared by two copies

In a hypothetical degree 57 Moore graph the intersection of two distinct induced Petersen copies is closed within either copy under the unique common neighbor of any nonadjacent pair. Each copy already provides that neighbor and the host permits only one. For any root v in the intersection at most two other common vertices are nonadjacent to v.

For a finite proof label the Petersen graph by two-subsets of a five-set, disjointness giving adjacency. Index in lexicographic order from zero. Ground permutations allow root zero. Its remote points are one through six and neighbors seven through nine. Write one closure implication per nonadjacent pair. For instance one and two force six.

The appendix exhausts the nine remaining Boolean values. Under all thirty implications either all ten points occur or at most two of the six remote points occur. Distinct copies exclude the first outcome.

## 2   Pricing endpoints by local multiplicity

At vertex v let r count deviations from 1540, c count nonzero corrections and u count copies containing it. By Study 674 an uncorrected deviation needs at least two copies. Each copy offers six remote points at v, so

    r <= 3u+c

If r is positive and c zero choose one copy through v. Its six remote points need other copies because all multiplicities at v are even. Each other copy supplies at most two, so u is at least four. Positive c pays the cost directly. At r at least 22 the first inequality gives a stronger second cost.

    r>0  implies  u+4c >= 4       r>=22  implies  u+4c >= 8

## 3   A good core of minimum degree 22

If the active endpoint count s reaches 805 the first cost suffices. Otherwise start from these endpoints and peel remaining degrees below 22 as in Study 671. At step 100 the first hundred vertices would each have at least 36 neighbors in the union of size t at most 904. Mixing would require

    100(36*3250-57t)^2 <= 64(3150)t(3250-t)

Even 904 fails and there are at most 99 additional deletions. The remainder is connected since every component has at least 485 vertices and in a split the larger side has at least 1173, contradicting the no-edge bound in Section 3 of Study 671.

## 4   The second charge for boundary rows

By Study 672 the j nonzero boundary rows are active endpoints with r at least 22. Rank is at most s plus 99 plus j. Study 670 and the skew branch guarantee rank at least 904, so s plus j is at least 805. Summing charges counts each copy ten times and each correction twice.

    10P+8d >= 4(s+j) >= 3220

For s already at least 805 set j to zero. Lean checks labeled closure, both charges, numerical mixing and final combination. The graph-to-closure and spectral transfers are textual. The program regenerates closure constraints for every root.

## All rooted proper closed sets

Check all 1024 subsets, grouped by size and number of vertices remote from the root.

    size   remote     rooted
       1        0         10
       2        0         30
       3        0         30
       3        1         60
       4        0         10
       4        2         30
       5        2         60

## Peeling certificate for minimum degree 22

The last column uses worst-case peeling and the 904-dimensional rank floor.

        s      t        strict gap     min J
        0    100     1175265000000       805
       60    160     1064138400000       745
      120    220      956802600000       685
      180    280      853257600000       625
      240    340      753503400000       565
      300    400      657540000000       505
      360    460      565367400000       445
      420    520      476985600000       385
      480    580      392394600000       325
      540    640      311594400000       265
      600    700      234585000000       205
      660    760      161366400000       145
      720    820       91938600000        85
      780    880       26301600000        25
      804    904        1108224000         1

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P679.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S679
    def closed (a b c d e f g h i : Bool) : Bool :=
      (!true || !a || i) &&
      (!true || !b || h) &&
      (!true || !c || g) &&
      (!true || !d || i) &&
      (!true || !e || h) &&
      (!true || !f || g) &&
      (!a || !b || f) &&
      (!a || !c || e) &&
      (!a || !d || i) &&
      (!a || !g || f) &&
      (!a || !h || e) &&
      (!b || !c || d) &&
      (!b || !e || h) &&
      (!b || !g || f) &&
      (!b || !i || d) &&
      (!c || !f || g) &&
      (!c || !h || e) &&
      (!c || !i || d) &&
      (!d || !e || c) &&
      (!d || !f || b) &&
      (!d || !g || c) &&
      (!d || !h || b) &&
      (!e || !f || a) &&
      (!e || !g || c) &&
      (!e || !i || a) &&
      (!f || !h || b) &&
      (!f || !i || a) &&
      (!g || !h || true) &&
      (!g || !i || true) &&
      (!h || !i || true)
    theorem remote : forall  a b c d e f g h i : Bool,
        closed a b c d e f g h i = true  -> 
        (a && b && c && d && e && f && g && h && i) = true  \/ 
        a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat <= 2 := by decide +kernel
    theorem load (t c r : Nat) (active : 0 < r) (mass : r <= 3*t+c)
        (overlap : 0 < t  ->  c=0  ->  6 <= 2*(t-1)) : 4 <= t+4*c := by
      by_cases h : c=0
      * have e := overlap (by omega) h
        omega
      * omega
    theorem boundary (t c r : Nat) (active : 22 <= r) (mass : r <= 3*t+c) :
        8 <= t+4*c := by omega
    theorem growth (s t : Nat) (h : s <= t) (l : t <= 1625) :
        s*(3250-s) <= t*(3250-t) := by
      have e := Nat.mul_le_mul_left (t-s) (show s+t <= 3250 by omega)
      have w := Nat.mul_le_mul_right s h
      have z := Nat.mul_le_mul_right t h
      have p := Nat.mul_le_mul_right 3250 h
      simp only [Nat.mul_add,Nat.sub_mul,Nat.mul_comm s t] at e w z
      rw [Nat.mul_sub,Nat.mul_sub t 3250 t]
      omega
    theorem obstruction (t : Nat) (cap : t <= 904)
        (mix : 100*(36*3250-57*t)^2 <= 64*(3250-100)*(t*(3250-t))) :
        False := by
      have u := growth t 904 cap (by decide)
      have p : 36*3250-57*904 <= 36*3250-57*t := by omega
      have q := Nat.mul_le_mul p p
      simp only [Nat.pow_two] at mix
      omega
     
    theorem conclusion (s j p d rem rank : Nat)
        (wt : 4*(s+j) <= 10*p+8*d)
        (peel : s <= 804  ->  rem <= 99)
        (upper : s <= 804  ->  rank <= s+rem+j)
        (low : s <= 804  ->  904 <= rank) :
        3220 <= 10*p+8*d := by
      by_cases h : s <= 804
      * have a := peel h
        have b := upper h
        have c := low h
        omega
      * omega
    #print axioms remote
    #print axioms load
    #print axioms boundary
    #print axioms growth
    #print axioms obstruction
    #print axioms conclusion
    end S679

