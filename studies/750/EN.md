# Petersen copies, exchange corrections and obstructions to zero copies

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Every hypothetical degree-57 diameter-two Moore graph requires thirty times its Petersen count plus nonzero corrections to reach 872. Zero corrections force at least 126 copies. Two sets of necessary conditions remain for zero copies.

## V   Corrections and Petersen counts

Assume a simple graph with parameters (3250,57,0,1). Count induced Petersen copies P by vertex set. On the 3080 separated transports of each nonedge let e count even permutations, T count transpositions in cycle decompositions and p count copies through the pair. Use the counts of Studies 443, 621 and 700.

    delta=T-e         p+delta+e=1540         sum p=30P

Let d,m count nonzero and odd corrections, and b,B count departures of e from 1540 and odd values of e respectively. H uses odd tables as edges. D reads host adjacency times H on host edges over the binary field. Each departure costs a copy multiplicity or a correction.

    L=30P+d-b >= 0        B <= b        B <= 30P+m

## Why two arguments are needed

At zero B the parity matrix has empty support. Studies 731 to 740 control actual departures and centres. Studies 741 to 744 use ordered deletions and copy incidences. At positive B, Studies 701 to 720 exclude small odd-table counts directly.

    B=0     b>=2224     30P+2d>=4448+m     5P+2d>=2154
    B>0     30P+m >= B >= 872

With positive B and vanishing D, Studies 721 to 730 give at least 1858 odd tables. Studies 747, 748 and 749 treat support below 165, from 165 to 318 and above 318. Centre capacity and partner counts give an additional bound. By Study 660 at most four odd corrections ensure zero directions.

    B>0, D=0      B>=1858        P+m>=126

## Consequences for the main question

Always thirty times P plus d reaches 872 plus L. At exactly 872 every payment falls on an odd table and m equals d. Since at most four odd corrections would force B at least 1858, equality requires P at most 28 and m at least 32.

At zero d the branches give 431 and 126 respectively. At zero P we have b equal to d and B equal to m, so m must reach 872 or m must vanish with d at least 2224. In the first case vanishing directions further require m at least 1858.

Both correction distributions remain unresolved. Neither universal Petersen containment nor existence of the ambient graph follows. Further progress requires controlling large correction sets directly from the transports.

## Scope of verification

Lean combines count interfaces and excludes zero copies at low correction levels. The collected proof additionally links table identities, interval certificates and deletion budgets.

Find minimum integers allowed by the two branches at zero, four or unspecified odd corrections. Only the displayed necessary inequalities are tested.

## Conditional floors versus nonzero corrections

Find minimum integers allowed by the two branches at zero, four or unspecified odd corrections. Only the displayed necessary inequalities are tested.

         d      m=0      m=4     unknown m
         0      126        -          126
         2      126        -          124
         4      126      122          122
         6      126      122           29
        10      126      122           29
        20      126      122           29
        32      126      122           28
        50      126      122           28
       100      126      122           26
       200      126      122           23
       400      126      122           16
       600      126      122           10
       760      126      122            4
       800      111      111            3
       870       91       91            1
       872       91       91            0
       900       89       89            0
      1076       77       77            0
      1200       69       69            0
      1858       25       25            0
      2100        9        9            0
      2222        1        1            0
      2224        0        1            0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P750.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S750
    def Bounds (P d m b B L : Nat) : Prop :=
      m <= d  /\  b+L=30*P+d  /\  B <= b  /\  B <= 30*P+m  /\ 
      (B=0  ->  2224 <= b  /\  4448+m <= 30*P+2*d  /\  2154 <= 5*P+2*d)  /\ 
      (0 < B  ->  872 <= B  /\  (m <= 4  ->  1858 <= B  /\  126 <= P+m))
    theorem results (P d m b B L : Nat) (h : Bounds P d m b B L) :
        872+L <= 30*P+d  /\ 
        (30*P+d=872  ->  m=d  /\  P <= 28  /\  32 <= m  /\  B=872  /\  L=0)  /\ 
        (d=0  ->  126 <= P  /\  (B=0  ->  431 <= P))  /\ 
        (P=0  ->  872 <= m  \/  2224 <= d)  /\ 
        (m <= 871  ->  d <= 2223  ->  0 < P) := by
      unfold Bounds at h
      omega
    theorem noCopy (p e : Nat) (t : Int) (a : (p:Int)+t+e=1540) (b : p=0) :
        (e=1540  iff  t=0)  /\  (e:Int)%2=t%2 := by omega
    #print axioms results
    #print axioms noCopy
    end S750

