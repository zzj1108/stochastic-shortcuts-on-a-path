# Conservation slack controls the exceptional degree tail

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the even branch let b count nonedges deviating from 1540 and s count all deviation endpoints. Study 666 shows b is at least s. We prove that the sum of exceptional degrees in excess of four is at most six times their difference. Positive and negative deviations may cancel within one angle.

## 1   Separating two losses

Place each exceptional pair with weight e minus 1540 in the neighborhood of its unique center. At center y let t count edges and l vertices of nonzero weighted degree. Another n nonisolated vertices have zero weighted degree. Let I indicate positive l and u be local slack.

    u=t-n-I >= 0       l <= 2I+2u

Zero-sum vertices have ordinary degree at least two, giving both inequalities by handshaking. For each active v let z(v) count its zero-sum appearances. By bilateral conservation in Study 666 its nonzero-flow appearances number exactly l(v) at center v. Hence

    g(v)=I(v)+z(v)-1 >= 0       b-s=sum u + sum g

Sum g only over active points and u over every center. A center carrying nonzero flow is active. A center isolated in the deviation graph may still have cancelling angles, so its u must be retained.

## 2   Local degree truncation

Cap ordinary degrees at two on nonzero flows and three on zero sums. Let E count removed units. If E is positive at least one truncated degree exceeds its minimum by one. The truncated sum is at least l plus twice n plus one, enough to pay twice n plus two when l is positive. With l zero only twice n is needed.

    E <= 2u

For zero E the result is direct. Capping zero-sum degrees at two would lose this extra unit when l equals one, so the same proof would fail.

## 3   Regrouping by endpoint

Regroup removed units by endpoint to get E_v. The exceptional degree r(v) is the sum of ordinary degrees of that point across angle graphs. Section 1 gives

    r(v) <= 2l(v)+3z(v)+E_v <= 4+4u(v)+3g(v)+E_v

Every term after four is nonnegative. Summing and applying Section 2 gives

    sum_v max(r(v)-4,0) <= 6(b-s)

Thus equality of b and s bounds all exceptional degrees by four. For k at least four the number above k times k minus three is at most six times the slack. Near equality this improves direct degree summation.

## 4   Checks

Lean verifies truncated budgets and endpoint combination. The program independently enumerates small angle graphs. The geometric source of conservation is Study 666 and is not assumed for arbitrary weighted graphs.

## Truncation costs for angle graphs

Enumerate signed unit weights through five vertices, omit isolates and group by local slack.

       v  slack    maxE    paid     count
       2      0       0       0         2
       3      0       0       0        12
       3      1       0       2         6
       3      2       0       4         2
       4      0       0       0        30
       4      1       1       2       144
       4      2       2       4       200
       4      3       2       6       150
       4      4       2       8        48
       4      5       4      10        64
       5      0       0       0       240
       5      1       2       2      1200
       5      2       3       4      4790
       5      3       4       6      7330
       5      4       4       8     10854
       5      5       6      10     12052
       5      6       7      12     11040
       5      7       8      14      6480
       5      8       9      16      1560
       5      9      10      18       102

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P686.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S686
    def flag (l : Nat) := if l=0 then 0 else 1
    theorem localCost (l n t E clipSum : Nat)
        (total : 2*t=E+clipSum) (lo : l+2*n <= clipSum)
        (pay : E>0  ->  l+2*n+1 <= clipSum) :
        n+flag l <= t  /\  E <= 2*(t-n-flag l)  /\ 
        l <= 2*flag l+2*(t-n-flag l) := by
      unfold flag
      split <;> omega
    theorem point (l n r e u : Nat)
        (one : l <= 2*flag l+2*u)
        (charge : r <= 2*l+3*n+e)
        (active : 1 <= flag l+n) :
        r-4 <= 4*u+3*(flag l+n-1)+e := by
      unfold flag at *
      by_cases h : l = 0 <;> simp [h] at * <;> omega
    theorem sumCost (b s gaps localSlack excess total : Nat)
        (a : b=s+gaps+localSlack)
        (c : excess <= 2*localSlack)
        (t : total <= 4*localSlack+3*gaps+excess) :
        total <= 6*(b-s) := by omega
    theorem high (r k h b s : Nat) (a : h*(k-3) <= r) (c : r <= 6*(b-s)) :
        h*(k-3) <= 6*(b-s) := by omega
    #print axioms localCost
    #print axioms point
    #print axioms sumCost
    #print axioms high
    end S686

