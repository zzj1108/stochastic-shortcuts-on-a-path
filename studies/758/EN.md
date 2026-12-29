# Injecting zero rows into the opposite odd neighbourhood

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

On every odd pair the number of zero-row neighbours at one end is strictly below the opposite odd degree. Witnesses split by centre with even surplus per group.

## I   Transport parity and local cancellation

Let Z index zero rows of V in Study 751. Given odd pair xy take any host neighbour a of x in Z. Row a of AH vanishes, so coordinate y occurs evenly, once from x. Another H neighbour b of y must also neighbour a.

Such b is nonadjacent to x with a as unique centre. Candidate pools for distinct a are disjoint. Let z count these neighbours of x and l denote the odd degree at y.

    l = 1+z+2u+r

Removing one witness from each pool leaves an even total twice u. There are r partners outside after excluding x. Equality in the lower bound requires singleton pools accounting for every other partner.

Even if a itself neighbours y the witness remains possible since yb is a nonedge. No activity assumption on a was used.

## Scope of verification

Lean checks capacity and equality from nonempty disjoint groups.

Build small graphs and test disjoint witness pools for every ordered nonedge and every centre.

## Partner pools at different centres

Build small graphs and test disjoint witness pools for every ordered nonedge and every centre.

     degree   pairs   pools tested    max collision
          3      60            180              0
          7    2100          14700              0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P758.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S758
    theorem witnesses (z l u r : Nat) (p : l=1+z+2*u+r) :
        z < l  /\  (l=z+1  iff  u=0  /\  r=0) := by omega
    theorem separate {\u03b1 : Type} (f : \u03b1  ->  \u03b1) (u v b : \u03b1)
        (x : f b=u) (y : f b=v) : u=v := x.symm.trans y
    #print axioms witnesses
    #print axioms separate
    end S758

