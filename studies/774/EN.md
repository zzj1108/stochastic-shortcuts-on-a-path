# Angular incidences beyond a minimum cut

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For a fixed side of size 58, the excess over 1624 pays exactly for noncut incidences and even repetitions along the cut.

## III   Global bounds and odd corrections

Use layers X,Y,Z of Study 773. Write B for odd pairs and s for B less 1624. Each pair supplies two directed incidences from its centre to the two endpoints. Each cut edge has exactly one odd orientation. Reserve one incidence there.

    2B=3248+2s

This leaves twice s incidences. Let k be odd degree and d directional outdegree. At v the incoming incidence count equals k and the outgoing count dominates d. Y has two cut edges per vertex and Z none.

    w(v)=k(v)+d(v)-2[v in Y]       v in Y union Z

Thus w is nonnegative and sums to at most four times s over the two layers, each extra incidence charging at most both endpoints. Also the excess above two in Y plus total k in Z is at most twice s when counting only arrivals.

## Scope of verification

Lean proves the parity split for lists and checks layer totals.

Enumerate six-vertex angle graphs and cut labels, comparing incidences, odd directions and repetitions.

## Direct angular enumeration

Enumerate six-vertex angle graphs and cut labels, comparing incidences, odd directions and repetitions.

     labelled   edge sets     max residual   min residual
            0       32768               30              0
            1       32768               29              0
            2       32768               28              0
            3       32768               27              0
            4       32768               26              0
            5       32768               25              0
            6       32768               24              0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P774.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S774
    theorem parity (L : List Nat) :
        L.sum=(L.map (fun n => n%2)).sum+2*(L.map (fun n => n/2)).sum := by
      induction L with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons,List.sum_cons]; omega
    theorem layers (s i j k t : Nat) (p : i <= 2*s) (q : j <= 2*s)
        (e : k+t <= 3248+i+j) : k+t <= 3248+4*s := by omega
    #print axioms parity
    #print axioms layers
    end S774

