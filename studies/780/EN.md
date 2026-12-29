# Three directional regimes and the cost in odd corrections

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With positive support, nonzero symmetric, zero and asymmetric directions respectively require at least 1208, 1858 and 1660 odd pairs. With no copies these are costs in odd corrections.

## III   Global bounds and odd corrections

Let P count induced Petersen copies, m odd corrections and B positive odd support. Each copy contains thirty nonedges so B is at most thirty times P plus m. Let D restrict AH to edges.

Study 770 gives the uniform floor 1208. Nonzero symmetric D has even degrees and at least five edges, so the even m is at least six. For zero D use the case analysis of Studies 730 and 747 to 749. For asymmetric D use Study 779.

    symmetric, D nonzero       30P+m >= 1208      m>=6
    D zero                     30P+m >= 1858      P+m>=126
    asymmetric                 30P+m >= 1660      m>=1624

Equality at 1208 in thirty times P plus m requires the first regime, P at most 40 and m at least eight. At zero P correction parity is the odd indicator on every pair and B equals m.

Each regime allows sufficiently many corrections. None establishes universal containment.

## Scope of verification

Lean checks correction floors, equality and exclusion at low correction counts across the three regimes.

For fixed P compute the smallest even lower limit on m using the directional costs too.

## Cost at small copy counts

For fixed P compute the smallest even lower limit on m using the directional costs too.

       P    sym D !=0     zero D    asymmetric
       0          1208      1858          1660
       1          1178      1828          1630
       2          1148      1798          1624
       4          1088      1738          1624
       8           968      1618          1624
      12           848      1498          1624
      20           608      1258          1624
      25           458      1108          1624
      30           308       958          1624
      32           248       898          1624
      36           128       778          1624
      38            68       718          1624
      39            38       688          1624
      40             8       658          1624
      41             6       628          1624
      50             6       358          1624
      60             6        66          1624
     100             6        26          1624
     126             6         0          1624

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P780.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S780
    def Cases (B P m : Nat) :=
      (1208 <= B  /\  6 <= m)  \/  (1858 <= B  /\  126 <= P+m)  \/  (1660 <= B  /\
          1624 <= m)
    theorem join (B P m : Nat) (a : B <= 30*P+m) (h : Cases B P m) :
        1208 <= 30*P+m  /\  (30*P+m=1208  ->  8 <= m  /\  P <= 40  /\  B=1208)  /\ 
        (P=0  ->  1208 <= m)  /\  (m <= 4  ->  126 <= P+m) := by
      unfold Cases at h
      omega
    #print axioms join
    end S780

