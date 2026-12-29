# Large combined degrees in two edge-disjoint graphs

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

The number of large combined degrees in the odd and symmetric direction graphs obeys a quadratic constraint. Two thresholds give caps of 33 and 29.

## III   Symmetric directions and projections

H uses host nonedges and D uses host edges. Under symmetry they are edge-disjoint simple graphs. Choose any w vertices with combined degree at least a. Let i, j and r count undirected union edges inside, crossing and outside.

    aw <= 2i+j       R+T=2(i+j+r)       2i <= w(w-1)
    aw <= R+T        (2a+1)w <= R+T+w^2

Without the first constraint the quadratic test becomes feasible again at very large w. At a equal to 62 and budget 3054, w is at most 49. Every size from 34 to 49 then violates the quadratic test. Thus the subset chosen in Study 827 has size at most 33.

## A second threshold

At budget 2910 use a equal to 64. First w is at most 45 and then 30 through 45 are excluded. Here large vertices of direction degree zero can be included. The following studies establish this budget and prove coverage of H.

## Scope of verification

Lean checks degree elimination and the exclusions on both finite intervals.

List the necessary total degree for each threshold including exterior contributions.

## Last sizes allowed by the degree sum

List the necessary total degree for each threshold including exterior contributions.

     threshold   size    needed    budget    slack
            62     30      2850      3054      204
            62     31      2914      3054      140
            62     32      2976      3054       78
            62     33      3036      3054       18
            62     34      3094      3054      -40
            62     35      3150      3054      -96
            62     36      3204      3054     -150
            62     37      3256      3054     -202
            64     26      2678      2910      232
            64     27      2754      2910      156
            64     28      2828      2910       82
            64     29      2900      2910       10
            64     30      2970      2910      -60
            64     31      3038      2910     -128
            64     32      3104      2910     -194
            64     33      3168      2910     -258

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P828.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S828
    theorem count (i j r w a u : Nat) (p : a*w <= 2*i+j)
        (q : u=2*(i+j+r)) (h : 2*i+w <= w*w) :
        a*w <= u  /\  (2*a+1)*w <= u+w*w := by
      rw [Nat.add_mul,Nat.mul_assoc, Nat.one_mul]
      omega
    theorem caps : forall  i : Fin 50,
        let w := i.val
        (125*w <= 3054+w*w  ->  w <= 33)  /\ 
        (129*w <= 2910+w*w  ->  w <= 29) := by decide +kernel
    #print axioms count
    #print axioms caps
    end S828

