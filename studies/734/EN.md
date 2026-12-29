# A 600-vertex cover retaining individual departure degrees

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the even branch the union of vertices with departure degree above k, local sum at least 57 and deficient centres has size at least 600, for every threshold k from two through 56.

## IV   Spectra and boundaries in the even branch

Let S contain endpoints of tables departing from 1540, r the departure degree and q host degree into S. Let C consist of points with q at least 57 minus k and a count neighbours in C. Study 684 gives each departure uv with r(v) at most k the constraint

    q(u)+a(v)+r(v) >= 57

Take X where r exceeds k or q plus a plus r reaches 57. For a pair outside X in both positions the two directed constraints sum to at most 112 against a requirement of 114. Thus X covers departures.

## The necessary centre correction

Reaching 57 minus k in q alone does not imply a sum of 57. For edge-ratio propagation we use the union of X and C. The strengthened condition needs the actual degree only outside C.

    Y = X union C

Outside Y each point has more than k original neighbours outside S. Study 685 unifies edge ratios per remaining component. If Y has at most 599 members at most 14 more lie outside its giant component, contradicting the cover floor 614 in Study 683. Thus Y has size at least 600.

## Scope of verification

Lean checks endpoint exclusion and the residual neighbour threshold.

Enumerate degrees and two neighbour counts, showing how many triples the older rule additionally counts.

## Effect of keeping the true degree

Enumerate degrees and two neighbour counts, showing how many triples the older rule additionally counts.

       k    prior triples    retained    dropped
       3             7516        7192        324
       4             9665        9135        530
       5            11916       11136        780
       6            14266       13195       1071
       7            16712       15312       1400
       8            19251       17487       1764
       9            21880       19720       2160
      10            24596       22011       2585
      11            27396       24360       3036
      12            30277       26767       3510
      13            33236       29232       4004

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P734.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S734
    theorem cross (q a r p b s : Nat) (x : 57 <= q+b+s)
        (y : 57 <= p+a+r) : 57 <= q+a+r  \/  57 <= p+b+s := by omega
    theorem centre (q k : Nat) (p : k <= 56) (h : q < 57-k) :
        k < 57-q := by omega
    #print axioms cross
    #print axioms centre
    end S734

