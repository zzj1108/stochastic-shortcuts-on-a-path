# A factor-four degree tail under bilateral conservation

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For b nonzero real nonedges on s endpoints with degrees r, bilateral angular conservation bounds total degree above four by four times the edge-vertex gap. Study 686 used six.

## IV   Spectra and boundaries in the even branch

On each host edge xy assume the weighted degree of y at centre x equals that of x at centre y. Studies 666 and 689 establish this for numerical departures and exchange corrections in the even branch.

Use Study 731. At active v let z count zero-sum appearances and f aggregate discarded degrees there. Conservation identifies its nonzero appearances with l at centre v. Put g equal to I plus z minus one, which is nonnegative.

    r <= 2l+3z+f       (r-4)_+ <= 2(l-2)_+ +3g+f

Include inactive centres when summing u. Total f equals total E and total z equals total n. Reordering and applying the joint cost gives

    b-s = sum u+sum g
    sum (r-4)_+ <= 4(b-s)-sum g

The retained term further reduces the tail if many endpoints cancel in multiple directions.

## Scope of verification

Lean verifies scalar aggregation after switching from centres to endpoints.

Hold support fixed and vary slack, comparing both coefficients with the handshake constraint.

## Counts above a threshold

Hold support fixed and vary slack, comparing both coefficients with the handshake constraint.

       b     s    k   old    new   handshake
    2020  2000    5    60     40         408
    2020  2000    6    40     26         340
    2020  2000    7    30     20         291
    2020  2000    8    24     16         255
    2020  2000    9    20     13         226
    2050  2000    5   150    100         420
    2050  2000    6   100     66         350
    2050  2000    7    75     50         300
    2050  2000    8    60     40         262
    2050  2000    9    50     33         233
    2100  2000    5   300    200         440
    2100  2000    6   200    133         366
    2100  2000    7   150    100         314
    2100  2000    8   120     80         275
    2100  2000    9   100     66         244
    2200  2000    5   480    400         480
    2200  2000    6   400    266         400
    2200  2000    7   300    200         342
    2200  2000    8   240    160         300
    2200  2000    9   200    133         266
    2250  2000    5   500    500         500
    2250  2000    6   416    333         416
    2250  2000    7   357    250         357
    2250  2000    8   300    200         312
    2250  2000    9   250    166         277

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P732.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S732
    theorem point (l z g f r : Nat)
        (h : (if l=0 then 0 else 1)+z=g+1)
        (c : r <= 2*l+3*z+f) :
        r-4 <= 2*(l-2)+3*g+f := by split at h <;> omega
    theorem total (b s u g tail excess E : Nat)
        (a : b=s+u+g) (c : tail <= 2*excess+3*g+E)
        (p : 2*excess+E <= 4*u) : tail+g <= 4*(b-s) := by omega
    #print axioms point
    #print axioms total
    end S732

