# A canonical minimum cover and matching

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Under strict sparsity the heavy set is the unique minimum cover and its size equals the matching number, even if heavy vertices interact.

## I   Rectangular annihilation and small covers

In Study 704 the set W covers the t edges and each member has at least g minus w neighbours outside, strictly more than w. Omitting a member forces all its outer neighbours into an alternative cover. Counting both ends of internal edges cannot help.

## A direct matching construction

Order the heavy vertices arbitrarily. Choose an unused neighbour in L for each. Before step i only i minus one labels are forbidden. At the last step at least g minus twice w plus one choices remain.

    number of saturating matchings >= (g-w)! / (g-2w)!

With order fixed, different choices give different matchings since the heavy ends are prescribed. No matching exceeds w edges. A matching of size w cannot use an internal edge because that would need at least w plus one heavy endpoints.

Even deletion of any g minus twice w light vertices preserves this construction. One more deletion can cause failure in the complete bipartite equality model, giving a sharp resilience threshold.

## Scope of verification

Lean constructs distinct representatives by list recursion and checks exclusion of an omitted row.

For each cover size compute the worst final choice count and a matching count under any greedy order.

## Choices for successive representatives

For each cover size compute the worst final choice count and a matching count under any greedy order.

      w   last choices      log10 lower count
      1             57                1.75587
      2             55                3.48855
      3             53                5.19703
      4             51                6.88024
      5             49                8.53702
      6             47               10.16608
      7             45               11.76605
      8             43               13.33540
      9             41               14.87246
     10             39               16.37539
     11             37               17.84213
     12             35               19.27041
     13             33               20.65764
     14             31               22.00094
     15             29               23.29701
     16             27               24.54206
     17             25               25.73172
     18             23               26.86088
     19             21               27.92346
     20             19               28.91218
     21             17               29.81812
     22             15               30.63013
     23             13               31.33390
     24             11               31.91040
     25              9               32.33317
     26              7               32.56284
     27              5               32.53481
     28              3               32.12263

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P705.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S705
    theorem chooseDistinct (n : Nat) (sets : Nat  ->  Nat  ->  Prop)
        (supply : forall  i, i < n  ->  forall  used : List Nat, used.length <= i  
        -> 
          exists  x, sets i x  /\  x \u2209 used) :
        exists  a : List Nat, a.Nodup  /\  a.length=n  /\ 
          (forall  i, i < n  ->  exists  x, a[n-1-i]? = some x  /\  sets i x) := by
      induction n with
      | zero => exact <[], by simp>
      | succ n ih =>
        obtain <u,p,q,r> := ih (fun i h => supply i (by omega))
        obtain <x,v,k> := supply n (by omega) u (by omega)
        refine <x::u,List.nodup_cons.mpr <k,p>, by simp [q], ?_>
        intro i h
        by_cases b : i=n
        * subst i; exact <x,by simp,v>
        obtain <y,s,t> := r i (by omega)
        refine <y,?_,t>
        rw [show n+1-1-i=(n-1-i)+1 by omega, List.getElem?_cons_succ]
        exact s
    theorem omission (g w v : Nat) (a : 2*w < g) (p : g-w <= v) :
        w < v := by omega
    #print axioms chooseDistinct
    #print axioms omission
    end S705

