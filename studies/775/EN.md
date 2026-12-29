# Bilateral restriction on orientation imbalance

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Orientations from X into Y on the minimum cut cannot be arbitrarily rare. Odd pairs inside the first layer require cancellation supplied by the other layers.

## III   Global bounds and odd corrections

Let t count odd directions from X into Y and f the H edges within X. The first layer receives at least 3248 less t incidences. If exactly one endpoint lies in X exactly one incidence from the centre is off the cut. Study 774 permits at most twice s such edges.

    3248 <= t+2f+2s

Restrict the vanishing AHA of Study 639 to X. Internal A is a matching permutation, so each internal H edge creates one distinct unordered output. The ends of any other H edge each see at most two points of X, cancelling at most four outputs.

    f <= 4(B-f)         3248 <= 5t+18s

This permits ineffective or overlapping external contributions. Actual cancellation can impose stronger constraints.

## Scope of verification

Lean checks first-layer accounting and the lower bound on orientation count.

Scan all possible internal edge counts at each surplus and recover the minimum outward count.

## Orientation budget

Scan all possible internal edge counts at each surplus and recover the minimum outward count.

     surplus    internal cap    outgoing floor
           0            1299               650
           4            1302               636
           8            1305               622
          12            1308               608
          16            1312               592
          20            1315               578
          24            1318               564
          28            1321               550
          32            1324               536
          36            1328               520
          40            1331               506
          44            1334               492
          48            1337               478
          52            1340               464
          56            1344               448
          60            1347               434

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P775.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S775
    theorem pressure (t f B s : Nat) (p : B=1624+s)
        (a : 3248 <= t+2*f+2*s) (h : f <= 4*(B-f)) (l : f <= B) :
        3248 <= 5*t+18*s := by omega
    #print axioms pressure
    end S775

