# A dense row difference contradiction on sixty vertices

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

A sixty-cut requires at least 1668 odd tables. Excluding exterior partners makes internal rows nearly full. Their differences would yield a kernel word that is too short.

## IV   Common covers and directed cuts

Suppose B at most 1666 and use Study 835. Let f count H edges inside X. Exterior H edges can only lie within Z and both incidences are off the cut. A crossing H edge has one off-cut incidence. Thus f reaches B less twice s and total exterior H degree is at most twice s.

Give each inside point i deficit 60 less internal H degree, including its diagonal. The total is at most 292 since f reaches 1648. There are at least 1654 exterior twos. Remove points with positive H degree at themselves or an exterior neighbor. At most 58 times 12 are removed.

## Accounting for exterior coordinates

Each remaining y reads only the H rows of its two inside neighbors i and j. Since its own degree is zero, both cut directions leave y. Its AH row is nonzero and has weight at least 58. Within X it is the XOR of two dense rows, bounded by the two deficits. Outside X crossing partners may contribute at most 12 further positions.

Every clean point thus needs 46 deficit units. Each deficit repeats at most 57 times, whereas 46 times 958 exceeds 57 times 292. Parity of B gives the result.

## Scope of verification

Lean checks exceptional point removal, aggregate row deficits and the kernel weight contradiction.

Use the shortest cut and largest number of fours at every allowed excess.

## Conservative count of clean exterior twos

Use the shortest cut and largest number of fours at every allowed excess.

        s   clean min    deficit sum cap   needed min
        0        1654              15960        76084
        1        1538              16188        70748
        2        1422              16416        65412
        3        1306              16644        60076
        4        1190              16872        54740
        5        1074              17100        49404
        6         958              17328        44068

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P836.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S836
    theorem dense (B s f d y clean : Nat) (a : 1660 <= B)
        (b : s <= 6) (c : B <= f+2*s) (e : d+2*f=3600)
        (g : 1654 <= y) (h : y <= clean+116*s)
        (i : 46*clean <= 57*d) : False := by omega
    #print axioms dense
    end S836

