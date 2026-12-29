# Recovering a unique root from six remote vertices

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

If the six partners of a light point are exactly the six remote vertices in one Petersen copy, they determine the root. Seven candidate partners allow at most seven such roots.

## V   Copy bounds and zero-copy tests

In a Petersen copy the three neighbors of a root are independent. Each of its six remote points touches exactly one, leaving degree two among the remotes. Girth at least five forces a hexagon. Inducedness gives exactly these host edges on the six points.

Consecutive points have no common neighbor and points at distance two already have an internal center. Each neighbor of the root joins two remote points, necessarily opposite. Thus the set determines the three opposite pairs and their unique host centers. The unique common neighbor of any two centers is the root.

## No dependence on the cyclic labeling

Pad W from Study 846 to seven symbols. Every clean light belonging to exactly one copy has its remote set as H row. Record the unique missing symbol. Equal codes determine the same six-set and the same root. With fewer than six possible partners there are no such roots.

## Scope of verification

Lean checks opposite pairing on the hexagon and the capacity of missing-point codes. The program reconstructs all ten roots in the Petersen graph.

For every root count edges within the remote set, opposite pairs, centers and the recovered root.

## Two steps of root recovery

For every root count edges within the remote set, opposite pairs, centers and the recovered root.

     root    edges   pairs    centers   recovered
        0        6       3          3           0
        1        6       3          3           1
        2        6       3          3           2
        3        6       3          3           3
        4        6       3          3           4
        5        6       3          3           5
        6        6       3          3           6
        7        6       3          3           7
        8        6       3          3           8
        9        6       3          3           9

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P847.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S847
    def near (x y : Fin 6) : Bool := (x.val+1)%6==y.val || (y.val+1)%6==x.val
    theorem opposite : forall  x y : Fin 6, x != y  ->  near x y=false  -> 
        (forall  z : Fin 6, near x z=true  ->  near y z=false)  -> 
        (x.val+3)%6=y.val := by decide +kernel
    theorem code : forall  i j : Fin 7,
        (forall  q : Fin 7, q != i  iff  q != j)  ->  i=j := by decide +kernel
    #print axioms opposite
    #print axioms code
    end S847

