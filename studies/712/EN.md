# Decomposing an exterior row into closed neighbourhoods

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With symmetric directions every exterior row of AH is an exclusive sum of closed neighbourhoods of distinct direction endpoints. The endpoint count adds without cancellation.

## II   Adaptive covers of odd tables

Let A be Moore adjacency of degree 57, H odd tables and U their active set. Suppose the restriction D of AH to host edges is symmetric. Its degrees d are even and bounded by the corresponding H degrees k since each direction needs a different odd partner. Thus D is supported on U.

For z outside U the identity of Study 655 reduces to the following row with F equal to the identity plus A.

    (AH)_z = (AD)_z F

Move from z through a neighbour i and along a D edge. It cannot return to z. Different i cannot reach a common endpoint without a quadrangle. For the set Y of these endpoints the row is exactly the closed parity vector of Study 711.

    t = card(Y) = sum_{i adjacent z} d(i)

For an interior root, returns and additional H terms interfere. We use this formula only outside.

## Scope of verification

Lean checks the binary row identity and extraction of parity on lists.

At each root in the small Moore examples use fundamental cycles avoiding it to check endpoint disjointness and the closed expansion.

## Checking directed two-step paths

At each root in the small Moore examples use fundamental cycles avoiding it to check endpoint disjointness and the closed expansion.

     degree     roots     cycles    checks    largest
          3        10          4        40          4
          7        50        120      6000          4

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P712.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S712
    def parity : List Bool  ->  Bool
     | [] => false
     | x::xs => x ^^ parity xs
    theorem pair (x : Bool) (xs : List Bool) :
        parity (x::x::xs)=parity xs := by cases x <;> simp [parity]
    theorem read (a b c d e : Bool)
        (h : (a ^^ b ^^ c) = (d ^^ e)) (p : a=false)
        (q : c=false) (s : d=false) : b=e := by
      subst a; subst c; subst d; simpa using h
    #print axioms pair
    #print axioms read
    end S712

