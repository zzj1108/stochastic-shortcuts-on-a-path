# Propagation on a connected core and a boundary rank bound

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the even branch a fixed multiple of signed adjacency can be subtracted on a connected set of good vertices. Each remaining nonzero boundary row consumes at least the internal minimum degree in exceptional partners. Separating support size from this extra cost gives a rank bound.

## 1   Good vertices and a common ratio

Use Study 666 with baseline 1540. The symmetric zero-diagonal Q commutes with signed adjacency G. There are b exceptional pairs with endpoint set S of size s. Let E be a connected induced subgraph disjoint from S with minimum degree k at least three. Write T for its complement of size t.

On an edge take the ratio of the Q entry to the G entry. If both endpoints of a two-step path lie in E, commutation leaves only the unique common neighbor. The two oriented ratios along the path agree.

In the symmetric case reversal preserves the ratio and connectivity gives a common integer h. In the skew case outgoing ratios to three internal neighbors are pairwise negatives, forcing zero. Take h zero then. Thus R is symmetric, commutes with G and vanishes on the E principal block.

    R=Q-hG

## 2   A distinct partner for each internal neighbor

Take v in T and w in E with nonzero R(v,w). Since w meets no exceptional nonedge, vw is a host edge. For each internal neighbor z of w compare RG and GR at v,z. The latter vanishes because the R column of z can use only host neighbors and the sole common neighbor w lies in E.

    sum_{u in N(z) minus w} R(v,u)G(u,z) = -R(v,w)G(w,z)

The right side is nonzero so some u contributes. It differs from v and cannot be adjacent to v, which would supply another common neighbor of v and z. Thus vu is exceptional. Different z cannot use the same u since w and u would have two common neighbors.

## 3   Paying for boundary rank once

Let J be the nonzero rows from T to E, with size j. Write r(v) for exceptional degree. The injection gives the pointwise bound at each relevant boundary entry

    r(v) >= deg_E(w) >= k        s+(k-1)j <= 2b

The second inequality reserves one unit for each active endpoint and adds k minus one for J. The T rows span at most t dimensions. All remaining rows are supported on J, so

    rank R <= t+j       (k-1)rank R + s <= (k-1)t+2b

This saves a boundary charge since the T rows have already paid for one boundary block.

## 4   Checks

Lean checks three-way vanishing, nonzero-sum witnesses, the list injection and dimension accounting. The program checks disjoint partner pools at every oriented edge of two small Moore graphs. The commutation argument is in the text. The examples carry no existence implication at degree 57.

## Boundary witness pools

Check disjoint partner pools at every oriented edge. The final column counts choices of representatives per branch set.

      d     k       sets    union     choices
      3     1         60        2           2
      3     2         30        4           4
      7     1       2100        6           6
      7     2       5250       12          36
      7     3       7000       18         216
      7     4       5250       24        1296
      7     5       2100       30        7776
      7     6        350       36       46656

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P672.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S672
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
     
    theorem three (x y z : Int)
        (a : x = -y) (b : x = -z) (c : y = -z) : x=0  /\  y=0  /\  z=0 := by omega
    theorem witness (xs : List Int) (h : xs.sum != 0) :
        exists  a  in  xs, a != 0 := by
      induction xs with
      | nil => simp at h
      | cons x xs ih =>
        by_cases e : x = 0
        * simp [e] at h
          obtain <a,b,c> := ih h
          exact <a,by simp [b],c>
        * exact <x,by simp,e>
    theorem crossBudget (xs pool : List Nat) (f : Nat  ->  Nat)
        (nd : xs.Nodup) (mem : forall  x  in  xs, f x  in  pool)
        (unique : forall  x  in  xs, forall  y  in  xs, f x = f y  ->  x = y)
        (deg : 13 <= xs.length) : 13 <= pool.length :=
      Nat.le_trans deg (packing xs f pool nd mem unique)
    theorem rows (s j b t rank : Nat)
        (a : s+12*j <= 2*b) (c : rank <= t+j) :
        12*rank+s <= 12*t+2*b := by omega
    #print axioms packing
    #print axioms three
    #print axioms witness
    #print axioms crossBudget
    #print axioms rows
    end S672

