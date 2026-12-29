# A zero or 1296 dichotomy for odd tables

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical Moore graph of degree 57 one odd table implies at least 1296. Consequently thirty times the Petersen count plus the number of nonzero corrections reaches 1296 in every case.

## IV   Common covers and directed cuts

For an unordered nonedge let e count the even permutations among its 3080 separated transports. B counts tables where e is odd. If B is positive below 1296, parity from Study 651 gives at most 1294. Study 779 excludes asymmetric directions. Hence R is twice B and at most 2588.

Study 826 first gives T at most 466. Studies 827 to 830 reduce it to 322 using a direction cover. Study 831 gives a common cover at threshold 64 and Study 828 caps its size at 29. By Study 665 both graphs vanish, contradicting positive B.

## Across branches

Resume b, m, d, P and L from Study 800. Now d again counts nonzero corrections. Each odd table consumes a copy incidence or an odd correction. If B vanishes, the all-even branch in Study 800 gives at least 2229 deviations.

    B>0   implies   1296 <= B <= min(b,30P+m)
    30P+d=b+L >= 1296+L

The final inequality permits zero P. The gain comes from eliminating small odd supports without assuming a copy exists.

## Scope of verification

Lean combines the cover cap, rigidity, parity and two earlier branches. The cited studies supply the graph inputs.

For the required 30 vertices show the quadratic margin at direction budget 322. No direction cap is assumed beyond 2588.

## Cover deficit at small total degree

For the required 30 vertices show the quadratic margin at direction budget 322. No direction cap is assumed beyond 2588.

      odd tables    R     R+322    required    deficit
            1270  2540      2862        2970        108
            1272  2544      2866        2970        104
            1274  2548      2870        2970        100
            1276  2552      2874        2970         96
            1278  2556      2878        2970         92
            1280  2560      2882        2970         88
            1282  2564      2886        2970         84
            1284  2568      2890        2970         80
            1286  2572      2894        2970         76
            1288  2576      2898        2970         72
            1290  2580      2902        2970         68
            1292  2584      2906        2970         64
            1294  2588      2910        2970         60

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P832.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S832
    theorem dichotomy (B w b P m d L : Nat) (e : B%2=0)
        (s : 0 < B  ->  B < 1660  ->  30 <= w)
        (r : 2*B <= 2588  ->  B < 1660  ->  w <= 29)
        (a : B <= b) (u : B <= 30*P+m) (v : B=0  ->  2229 <= b)
        (z : 30*P+d=b+L) :
        (B=0  \/  1296 <= B  /\  1296 <= 30*P+m)  /\ 
        1296+L <= 30*P+d := by omega
    #print axioms dichotomy
    end S832

