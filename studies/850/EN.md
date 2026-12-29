# The 1296 bound for Petersen counts and the critical odd-triple decomposition

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical Moore graph of degree 57, thirty times the induced Petersen count plus the number of nonzero corrections reaches 1296. With no corrections at least 142 copies occur. At zero copies and positive odd support, at least 432 triples have odd weight. Equality forces a prescribed triangle decomposition.

## V   Copy bounds and zero-copy tests

## 1   Objects, normalization and results

Assume a simple strongly regular graph G with parameters (3250,57,0,1). Count induced Petersen copies P by vertex sets. Each unordered nonedge indexes a table. A third point making a pairwise nonadjacent triple with no common center gives one of 3080 separated triples. Compose the neighborhood matchings and remove three designated fixed points as in revised Study 621.

Write e for the even permutation count, T for the total number of transpositions in cycle decompositions and p for copies containing both endpoints. The correction is T less e. Let d and m count nonzero and odd corrections. Let b and B count e differing from 1540 and odd e. Studies 443, 621, 680 and 800 give

    p+T=1540         sum p=30P         L=30P+d-b >= 0

Counting table by table puts repetitions and cancellation into the loss L. Let H have the odd tables as edges. Restrict host adjacency times H to host edges over the binary field to get D. The principal conclusions are

    30P+d >= 1296+L            B>0  implies  30P+m >= B >= 1296
    d=0  implies  P>=142       d=B=0  implies  P>=454

## 2   Proof by cases

For positive B and asymmetric D, Studies 834 to 840 give B at least 1712, 1668 and 1696 for smaller cut sizes 58, 60 and at least 62 respectively. For symmetric D below 1296 odd tables, parity caps the degree sum at 2588. Two neighborhood costs and replication conservation in Studies 821 to 830 force direction degree sum at most 322.

Study 831 makes combined degrees at least 64 a common cover, of size at most 29 by Study 828. Study 665 forces empty H. Thus B reaches 1296. Every odd table needs a copy or an odd correction. At zero B Study 800 gives b at least 2229 and five times P plus twice d at least 2266. Both branches give the bound retaining L.

When d vanishes so do m and D. For positive B, Studies 816 to 820 and 841 to 849 classify supports by column weights, using twins, pentagons and remote-set reconstruction to obtain P plus m at least 142. At zero B divide 2266 by five and round up to 454.

## 3   Where triples enter

Weight each unordered separated triple by its transposition count less its evenness indicator. Let F count odd weights and W sum absolute weights. In Study 798, J counts paired odd contributions within tables and C is half the reduction in absolute mass through cancellation. Both F and W are even.

    3F=m+2J            3W >= 2d-m+2C

Studies 801 to 810 consider abstract representations. A binary boundary for the thirty nonedges of a copy requires exactly twenty terms at minimum. Real transport weights cannot be freely assigned by this argument. For overlapping copies Study 815 retains the number I of internal odd triples, giving

    20P+2I <= 2L+B+3F

## 4   Remaining zero-copy alternatives

At zero P the correction equals 1540 less e, so m equals B and d equals b. With positive B, three times F reaches 1296 plus twice J. For F equal to 432, B equals 1296 and J vanishes. Each nonedge belongs to at most one odd triple. By Study 801 these 432 triangles partition the edges of H. Directions are symmetric and nonzero.

At zero B we have d at least 2229 and three times W at least 4458 plus twice C. At W equal to 1486 each nonzero correction has absolute value two and C vanishes. Both zero-copy structures remain open. Even excluding them would only force copies in any such graph. Existence of the host would require a separate argument.

## Scope of verification

Lean proves the triple bounds and equality values from the two branch inequalities. Series.lean in the collection also proves the transfer for finite table lists and specifies graph inputs.

Vary odd pair loss J or sign cancellation C separately, keeping the other necessary conditions fixed. Floors do not certify realization.

## Cancellation and both zero-copy thresholds

Vary odd pair loss J or sign cancellation C separately, keeping the other necessary conditions fixed. Floors do not certify realization.

      J or C     F if B>0     W if B=0
           0          432         1486
           1          434         1488
           2          434         1488
           3          434         1488
           4          436         1490
           5          436         1490
           6          436         1490
           7          438         1492
           8          438         1492
           9          438         1492
          10          440         1494
          11          440         1494
          12          440         1494
          13          442         1496
          14          442         1496
          15          442         1496
          16          444         1498
          17          444         1498
          18          444         1498
          19          446         1500

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P850.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S850
    theorem alternatives (B m d J C F W : Nat) (p : m=B)
        (a : 0 < B  ->  1296 <= B) (b : B=0  ->  2229 <= d)
        (x : 3*F=m+2*J) (y : 2*d+2*C <= 3*W+m)
        (z : F <= W) :
        432 <= W  /\ 
        (0 < B  ->  432 <= F  /\  (F=432  ->  B=1296  /\  J=0))  /\ 
        (B=0  ->  1486 <= W  /\  (W=1486  ->  C=0  /\  d=2229)) := by omega
    theorem pairFree (J n : Nat) (p : J=0) (q : n/2 <= J) : n <= 1 := by omega
    #print axioms alternatives
    #print axioms pairFree
    end S850

