# Quartic residuals of signed adjacency and spectral packet bounds

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For an irreducible quartic in the symmetric case and zero edge ratio in the skew case, the residual rank is at least 1426. The proof needs closed walk counts through order four and conjugate multiplicities over the rationals.

## 1   A common squared variable

Use Study 666 at baseline 1540. G is signed real adjacency with transpose eps times G, where eps is a sign. Let Z be its Gram matrix. The absence of triangles and quadrangles gives diagonal 57, another 3192 unit signs per row and zeros elsewhere.

    Z=eps G^2      tr Z=185250      tr Z^2=3250(57^2+3192)=20933250
    Q=(Z-57I)^2-55(Z-57I)-3192I=Z^2-169Z+3192I

For integer h consider R equal to Q minus hG. In the symmetric case the kernel corresponds to zeros of the following quartic. In the skew case take only zero h and work directly with Z to avoid treating imaginary eigenvalues as real.

    p_h(t)=t^4-169t^2-h t+3192

## 2   Rational multiplicity and fourth powers

Suppose G is symmetric and the quartic irreducible over the rationals. If any root occurs in the integral characteristic polynomial of G, the other three occur with equal multiplicity. Symmetry precludes nonreal eigenvalues. Newton identities give the first four power sums of one packet as

    0       338       3h       44354

The fourth sum is independent of h since the first sum is zero. Each packet contributes 338 and 44354 to the first and second traces of Z.

## 3   Additional parity in the skew case

The target polynomial for Z is quadratic with discriminant 15793 strictly between the squares of 125 and 126. Thus both roots have equal multiplicities in the characteristic polynomial of Z. Both are positive by their sum, product and reality.

Each positive real eigenspace is invariant under G and the square of G there is the negative eigenvalue times the identity. Odd dimension would make the square of the determinant negative. Each multiplicity is therefore even. Two pairs form a packet with the same trace contributions as in Section 2.

## 4   A shifted-square certificate

Shift Z by 22 and square. The total trace and packet cost are below. All remaining real eigenvalues also contribute nonnegative amounts.

    tr (Z-22I)^2 = 14355250       44354-44(338)+4(22^2)=31418
    456(31418) <= 14355250 < 457(31418)

The kernel holds at most 456 packets. The residual rank is at least 3250 minus 1824. The shift comes from comparing two quadratic functions. The tables independently check the boundary with residual moment determinants.

## 5   Verification scope

Lean checks both multiplicity granularities, the discriminant and trace budgets. Spectral decomposition, rational conjugacy and invariant spaces are handled in the text. Reducible quartics may have isolated integer roots outside packet accounting and require a separate classification.

## Trace budgets for shifted squares

The last column uses eigenvalue packets of size four.

        x       trace   packet     cap     rank
       11    17251000    37402     461     1406
       12    16955250    36818     460     1410
       13    16666000    36242     459     1414
       14    16383250    35674     459     1414
       15    16107000    35114     458     1418
       16    15837250    34562     458     1418
       17    15574000    34018     457     1422
       18    15317250    33482     457     1422
       19    15067000    32954     457     1422
       20    14823250    32434     457     1422
       21    14586000    31922     456     1426
       22    14355250    31418     456     1426
       23    14131000    30922     456     1426
       24    13913250    30434     457     1422
       25    13702000    29954     457     1422
       26    13497250    29482     457     1422
       27    13299000    29018     458     1418
       28    13107250    28562     458     1418
       29    12922000    28114     459     1414
       30    12743250    27674     460     1410
       31    12571000    27242     461     1406
       32    12405250    26818     462     1402

## Independent residual moment test

The last column is the residual moment determinant. A negative value is infeasible.

       c   rank      sumZ      sumZ^2             det
     445   1470     34840     1195720       543882800
     446   1466     34502     1151366       497514552
     447   1462     34164     1107012       451272648
     448   1458     33826     1062658       405157088
     449   1454     33488     1018304       359167872
     450   1450     33150      973950       313305000
     451   1446     32812      929596       267568472
     452   1442     32474      885242       221958288
     453   1438     32136      840888       176474448
     454   1434     31798      796534       131116952
     455   1430     31460      752180        85885800
     456   1426     31122      707826        40780992
     457   1422     30784      663472        -4197472
     458   1418     30446      619118       -49049592
     459   1414     30108      574764       -93775368
     460   1410     29770      530410      -138374800
     461   1406     29432      486056      -182847888
     462   1402     29094      441702      -227194632

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P667.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S667
    def normCost (n : Int) := 20933250 - 370500*n + 3250*n*n
    def unitCost (n : Int) := 44354 - 676*n + 4*n*n
    theorem evaluations :
        normCost 22 = 14355250  /\  unitCost 22 = 31418  /\ 
        125^2 < 169^2-4*3192  /\  169^2-4*3192 < 126^2 := by decide
    theorem quartets (rank c : Nat) (a : rank+4*c=3250)
        (b : 31418*c <= 14355250) : 1426 <= rank := by omega
    theorem paired (rank c : Nat) (a : rank+2*c=3250)
        (b : 15709*c <= 14355250) : 1424 <= rank := by omega
    theorem skewEven (rank c : Nat) (a : rank+2*c=3250)
        (b : 15709*c <= 14355250) (even : c%2=0) :
        1426 <= rank := by omega
    theorem contraction (c : Nat) (e : 31418*c <= 14355250) :
        c <= 456 := by omega
    #print axioms evaluations
    #print axioms quartets
    #print axioms paired
    #print axioms skewEven
    #print axioms contraction
    end S667

