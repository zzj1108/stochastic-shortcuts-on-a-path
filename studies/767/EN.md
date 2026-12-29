# Coupling two budgets to control large covers

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Adding the replication budget on the same cover reduces the quadratic deduction. The estimate remains effective for large covers.

## II   Covering both graphs

Let R be twice the odd count with X,Y from Study 766. Add the degree sum on W to the budget of Study 763 restricted to Y. Charge X once and Y twice retaining replication.

    2R >= sum_X k + sum_Y (2k+dz)

On Y we need twice k plus dz plus five times g to reach 112. At d at least sixteen Study 764 suffices even retaining just five extra units per missing internal direction in this double price. At twelve and fourteen Study 760 gives z at least eleven and seven respectively.

    30g <= g(g-1)+240
    6(2k+dz)+g(g-1) >= 432

## The price of large covers

Use the tangent at fifteen in Study 765. Each member of X still pays 72, giving

    432w <= 12R+w(w-1)

The second budget never charges replication at X. The result remains valid even when X contains zero rows.

## Scope of verification

Lean checks three degree regimes and elimination of the replication budget.

Scan internal degree with the least allowed zero count and show the combined minimum slack.

## Local minima of the combined charge

Scan internal degree with the least allowed zero count and show the combined minimum slack.

        d   z floor    best g    minimum slack
       12        11        12             636
       14         7        14             506
       16         0        16               0
       18         0        18              90
       20         0        20             188
       22         0        22             294
       24         0        24             408
       26         0        26             530
       28         0        28             660
       30         0        30             798
       32         0        32             944
       34         0        34            1098
       36         0        36            1260
       38         0        38            1430
       40         0        40            1608
       42         0        42            1794
       44         0        44            1988
       46         0        46            2190
       48         0        48            2400
       50         0        50            2618
       52         0        52            2844
       54         0        54            3078
       56         0        56            3320

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P767.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S767
    theorem mixed (d g k U Q : Nat) (h : g <= d)
        (a : d+12*(d-g) <= k) (p : 30*g <= Q+240)
        (q : 16 <= d  \/  (d=12  /\  132 <= U)  \/  (d=14  /\  98 <= U)) :
        432 <= 6*(2*k+U)+Q := by omega
    theorem combine (x y i j L R Q : Nat) (a : 72*x <= i)
        (b : 432*y <= 6*(2*j+L)+Q) (c : i+j <= R) (d : j+L <= R) :
        432*(x+y) <= 12*R+Q := by omega
    #print axioms mixed
    #print axioms combine
    end S767

