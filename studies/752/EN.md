# Collision-free expansion of two-step directions

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

From a root z follow a host edge and then a direction edge. Apart from returns the endpoints are distinct, giving the exact row weight of FD and the overlap correction for V.

## I   Transport parity and local cancellation

Use H,D,V of Study 751 with symmetric D. At each z let k,d be degrees in H,D and c,t their sums over host neighbours. An odd direction requires a partner in its angle and distinct directions cannot share the same partner, so d is at most k.

In row z of AD exactly d paths return and cancel by parity. All other endpoints are nonadjacent to z. Two intermediate vertices sharing an endpoint would create a quadrangle through z. Thus the remaining t minus d positions occur once each.

    wt(AD_z) = t-d             wt((FD)_z) = t

## Intersection with odd pairs

The direction row misses that remote set. Let a count remote endpoints also joined to z in H. This yields the exact weight v and two usable lower bounds.

    v+2a=k+t         v>=d         v>=abs(k-t)

A zero V row therefore forces zero d and k equal to t. Conversely matching counts alone is insufficient. The two remote sets must coincide.

## Scope of verification

Lean checks the common-neighbour argument for distinct endpoints and the overlap accounting.

On small graphs test direction graphs formed by adding pentagons modulo two, comparing path sums and row weights.

## Actual two-step readings

On small graphs test direction graphs formed by adding pentagons modulo two, comparing path sums and row weights.

      degree   cycles used   max returns    sum t   sum weights
           3             1             2       30           30
           3             2             2       36           36
           3             3             2       54           54
           3             4             2       48           48
           3             5             2       54           54
           3             6             2       36           36
           3             7             2       54           54
           3             8             2       36           36
           7             1             2       70           70
           7             2             0        0            0
           7             3             2       70           70
           7             4             0        0            0
           7             5             2       70           70
           7             6             2      140          140
           7             7             2       70           70
           7             8             2      140          140

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P752.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S752
    theorem collision {\u03b1 : Type} (N : \u03b1  ->  \u03b1  ->  Prop) (z y u v :
         \u03b1)
        (one : forall  a b, N z a  ->  N a y  ->  N z b  ->  N b y  ->  a=b)
        (a : N z u) (b : N u y) (c : N z v) (e : N v y) : u=v :=
      one u v a b c e
    theorem weight (k d t a v : Nat) (h : v+2*a=k+t)
        (i : a <= k) (j : a+d <= t) :
        d <= v  /\  k <= v+t  /\  t <= v+k  /\  (v=0  ->  d=0  /\  k=t) := by omega
    #print axioms collision
    #print axioms weight
    end S752

