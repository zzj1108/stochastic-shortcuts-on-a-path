# Three integral moments and exact conjugate charges

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

On the entire spectrum remaining after seven and the cubic family we compute a quadratic sum, its squared norm and a translated square sum from closed walks through order four.

## IV   Spectral constraints on even tables

Take the polynomial u of Study 669. Full power sums of orders one to four are zero, 185250, zero and 20933250 from simplicity, regularity and absence of short cycles. Apply Newton identities to the quartic and subtract powers of seven to obtain the cubic sums.

    u(x)=6x^2-111x-803       cubic sums = -7,289,-1495,41953

Write U,S,T for sums over r residual eigenvalues of u, its square and the square of x plus six. Eigenvalues equal to minus six remain included here.

    U = -1498250+1286m-102k
    S = 3346622500-1653796m-4964178k
    T = 302250-169m-313k

## Two consistency checks

The translated cubic sum is 289 less 84 plus 108. Also squaring minus 1286 at seven gives 1653796. We will add the determinant price to these residual sums without subtracting the kernel a second time.

## Scope of verification

Lean checks constants, power-sum contributions and integer residual identities.

Use Newton recurrence for the cubic to recover contributions from the root, cubic family and full spectrum.

## Recomputing power sums

Use Newton recurrence for the cubic to recover contributions from the root, cubic family and full spectrum.

         name      root      triple       host
            u      -1286          102       -1498250
          u^2    1653796      4964178     3346622500
      shift^2        169          313         302250

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P783.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S783
    theorem constants :
        (6*185250-803*3250 : Int) = -1498250  /\ 
        (6*289+111*7-803*3 : Int)=102  /\ 
        1286*1286=1653796  /\  289+108=313+84  /\ 
        185250+36*3250=302250 := by decide
    theorem charges (m k S T : Int)
        (a : S+1653796*m+4964178*k=3346622500)
        (b : T+169*m+313*k=302250) :
        S+24*T=3353876500-1657852*m-4971690*k := by omega
    #print axioms constants
    #print axioms charges
    end S783

