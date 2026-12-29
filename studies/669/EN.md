# Integral square certificates for mixed spectral multiplicities

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Of the eight roots in Study 668 we treat all except four. In these seven cases the residual rank is at least 1103. For ratios divisible by four the guarantee rises to 1227. The argument turns a continuous spectral estimate into independently checkable integer certificates.

## 1   Closed walks through order four

Let G be a real symmetric signed adjacency of a degree 57 Moore graph. Study the rank of the quartic p_h applied to G for an edge ratio h. Global negation makes the integer root r positive. Denote its multiplicity by m and the common multiplicity of the three cubic roots by k. If the cubic is not totally real then k vanishes.

    p_h(x)=x^4-169x^2-hx+3192       nullity=m+3k

Take an integral quadratic u. Sum its square over all eigenvalues. Odd powers drop out by loop and triangle exclusion. Study 667 gives

    u(x)=a+bx+cx^2       T=3250a^2+185250(b^2+2ac)+20933250c^2

## 2   Pricing an entire conjugate family

The integer cost U is u(r) squared. When the cubic occurs, insert the full quartic power sums and subtract the integer root. The first sum vanishes and the third is three times h, giving

    V=4a^2+338(b^2+2ac)+6hbc+44354c^2-U
    m U + k V <= T

Each eigenvalue outside the kernel contributes a nonnegative square and its location is unnecessary. With the cubic present, the smaller of three times U and V times the nullity is at most three times T. Without the cubic use just mU, avoiding squares at nonreal roots.

## 3   Choosing certificates

For a single root use 3192 plus the product of r squared minus 57 and x squared minus 57. This uses orthogonality of the constant and centered quadratic under trace. For mixtures seek U and V divided by three close together and large relative to T, clear denominators and check each integer calculation.

For instance r seven gives h negative 384. The coefficients are negative 803, negative 111 and 6. The following inequality allows at most 2023 kernel dimensions.

    1653796 m + 4964178 k <= 3346622500

## 4   Bounds and independent checks

In order of roots 1, 2, 3, 14, 6, 7 and 12 the rank floors are 1611, 1522, 1363, 2790, 1103, 1227 and 1428. Ratios divisible by four leave only 1, 3 and 7. Study 667 separately supplies 1426 for irreducible quartics.

Lean evaluates the costs and checks dimension inequalities. The program enumerates every allowed k to compare integral optimization with direct bounds. No optimality of the chosen quadratics is claimed. Root four creates unbalanced costs and is reserved for a parity constraint on multiplicities.

## Integral square certificates

Each row gives three polynomial coefficients. Cubic costs are omitted when the cubic is absent.

      r      a     b    c           U          V             T   rank
      1   6384     0  -56    40043584          -   65646672000   1611
      2   6213     0  -53    36012001          -   62254374000   1522
      3   5928     0  -48    30206016          -   57015504000   1363
     14  -4731     0  139   506835169          -  233549862000   2790
      6   -820   -99    7     1350244    4051228    2899994500   1103
      7   -803  -111    6     1653796    4964178    3346622500   1227
     12   -425   -47   19     3052009    9152399    5561364250   1428

## Integer multiplicity replay

The final column is the excess in the tripled budget for one more dimension.

      r     cap   exact    rank       excess
      1    1639    1639    1611     74417280
      2    1728    1728    1522     31127187
      3    1887    1887    1363     40362624
     14     460     460    2790    303452727
      6    2147    2147    1103       988836
      7    2023    2023    1227      1981812
     12    1822    1822    1428       730627

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P669.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S669
    def total (a b c : Int) := 3250*a*a + 185250*(b*b+2*a*c) + 20933250*c*c
    def root (r a b c : Int) := (a+b*r+c*r*r)^2
    def cubic (r h a b c : Int) :=
      4*a*a + 338*(b*b+2*a*c) + 6*h*b*c + 44354*c*c - root r a b c
    theorem cost1 : total (6384) (0) (-56) = 65646672000  /\ 
        root 1 (6384) (0) (-56) = 40043584 := by decide
    theorem rank1 (m d : Nat)
        (dim : m+d=3250)
        (tr : 40043584*m <= 65646672000) : 1611 <= d := by omega
    theorem cost2 : total (6213) (0) (-53) = 62254374000  /\ 
        root 2 (6213) (0) (-53) = 36012001 := by decide
    theorem rank2 (m d : Nat)
        (dim : m+d=3250)
        (tr : 36012001*m <= 62254374000) : 1522 <= d := by omega
    theorem cost3 : total (5928) (0) (-48) = 57015504000  /\ 
        root 3 (5928) (0) (-48) = 30206016 := by decide
    theorem rank3 (m d : Nat)
        (dim : m+d=3250)
        (tr : 30206016*m <= 57015504000) : 1363 <= d := by omega
    theorem cost14 : total (-4731) (0) (139) = 233549862000  /\ 
        root 14 (-4731) (0) (139) = 506835169 := by decide
    theorem rank14 (m d : Nat)
        (dim : m+d=3250)
        (tr : 506835169*m <= 233549862000) : 2790 <= d := by omega
    theorem cost6 : total (-820) (-99) (7) = 2899994500  /\ 
        root 6 (-820) (-99) (7) = 1350244  /\ 
        cubic 6 (-266) (-820) (-99) (7) = 4051228 := by decide
    theorem rank6 (m k d : Nat)
        (dim : m+3*k+d=3250)
        (tr : 1350244*m + 4051228*k <= 2899994500) : 1103 <= d := by omega
    theorem cost7 : total (-803) (-111) (6) = 3346622500  /\ 
        root 7 (-803) (-111) (6) = 1653796  /\ 
        cubic 7 (-384) (-803) (-111) (6) = 4964178 := by decide
    theorem rank7 (m k d : Nat)
        (dim : m+3*k+d=3250)
        (tr : 1653796*m + 4964178*k <= 3346622500) : 1227 <= d := by omega
    theorem cost12 : total (-425) (-47) (19) = 5561364250  /\ 
        root 12 (-425) (-47) (19) = 3052009  /\ 
        cubic 12 (-34) (-425) (-47) (19) = 9152399 := by decide
    theorem rank12 (m k d : Nat)
        (dim : m+3*k+d=3250)
        (tr : 3052009*m + 9152399*k <= 5561364250) : 1428 <= d := by omega
    #print axioms cost1
    #print axioms rank1
    #print axioms cost2
    #print axioms rank2
    #print axioms cost3
    #print axioms rank3
    #print axioms cost14
    #print axioms rank14
    #print axioms cost6
    #print axioms rank6
    #print axioms cost7
    #print axioms rank7
    #print axioms cost12
    #print axioms rank12
    end S669

