# Second-layer partners and twenty-seven third-layer witnesses

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

A second-layer point with a degree-two odd partner in the same layer has at least 27 nonzero projections among its 28 third-layer neighbours.

## III   Global bounds and odd corrections

Use Studies 773 to 776. Call y in Y witnessed if some H neighbour p in Y has k(p) equal to two. For z in Z adjacent to y the position z,p of AH already receives one from y. Only the other partner of p can cancel it.

That partner and y have at most one common neighbour. For a witnessed vertices and n nonzero Z rows Study 773 gives

    27a <= 29n

## Unwitnessed vertices

Let t count odd directions from X into Y. It is at most total odd degree in Y. Start witnessed vertices at twice a, with total excess above two at most twice s over Y. From the others each H edge into X or Z uses at least one noncut incidence, costing at most twice s in total.

Every partner in Y of an unwitnessed vertex has degree at least four since positive degrees are even. Such degrees sum to at most twice their excess above two, at most four times s. Thus

    t <= 2a+8s

## Scope of verification

Lean checks cancellation exceptions, cross-layer double counting and total orientation costs.

Exhaust small cancellation sets and then evaluate the 28-point formula.

## Witnesses at general partner degree

Exhaust small cancellation sets and then evaluate the 28-point formula.

     partner k    other partners     forced rows
             2                 1              27
             4                 3              25
             6                 5              23
             8                 7              21
            10                 9              19
            12                11              17
            14                13              15
            16                15              13
            18                17              11
            20                19               9
            22                21               7
            24                23               5
            26                25               3
            28                27               1
            30                29               0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P777.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S777
    theorem count (a n s t E H L : Nat)
        (e : E <= 2*s) (h : H <= 2*E) (l : L <= 2*s)
        (p : t <= 2*a+E+H+L) (u : 27*a <= 29*n) :
        t <= 2*a+8*s  /\  27*t <= 58*n+216*s := by omega
    theorem exception (q h : Nat) (p : 28 <= q+h) (a : h <= 1) :
        27 <= q := by omega
    #print axioms count
    #print axioms exception
    end S777

