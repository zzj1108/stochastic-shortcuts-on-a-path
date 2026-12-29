# A 1208 bound for Petersen counting and two zero-copy obstructions

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical Moore graph of degree 57 and diameter two, thirty times the Petersen count plus the number of nonzero corrections reaches 1208. Without corrections there are at least 126 copies, rising to 454 for even tables. Two necessary regimes for zero copies remain open.

## V   Copy incidences and obstructions

## 1   Objects and main bound

Assume X is a simple graph with parameters (3250,57,0,1). Let P count induced Petersen vertex sets. For each unordered nonedge uv there are 3080 choices of third vertex making an independent triple without a common centre. Compose the three neighborhood matchings and remove three specified fixed points to obtain a transport on 54 symbols.

In this table e counts even permutations, T counts transpositions in the cycle decompositions and p counts copies containing both endpoints. A permutation can contribute several transpositions. We use the identities of Study 443, revised Study 621 and Study 680.

    delta=T-e        p+delta+e=1540         sum p=30P

Write b for departures of e from 1540, B for odd e, d for nonzero corrections and m for odd corrections. Each departure consumes a copy incidence or a nonzero correction. Define L as their combined charge less b, accounting for repetition and cancellation.

    30P+d=b+L >= 1208+L          L>=0

## 2   Positive odd support

Let H be the binary graph of odd tables and D the binary product of host adjacency with H restricted to directed host edges. For positive B, Studies 751 to 770 use two local injections for a common cover. Under B at most 1206 this gives at most 24 vertices against the 30 required by Study 665. Evenness of B then yields

    1208 <= B <= min(b,30P+m)

Studies 771 to 779 raise the asymmetric D floor to 1660 and require m at least 1624. If D vanishes, Studies 730 and 747 to 749 still give B at least 1858 and P plus m at least 126. Study 660 forces vanishing D for m at most four.

## 3   All counts e even

Here H is empty. Studies 781 to 788 use a shifted determinant and fourth moments to raise the quartic rank to 1231. Studies 789 to 791 estimate a joint cover and variance. Together with the parity accounting of Study 740 this gives the first line. Studies 792 to 797 peel at four degrees and combine their tails for the second.

    b >= 2229          30P+2d >= 4458+m
    5P+2d >= 2266      d=0 implies P>=454

Thus without corrections P reaches 126 regardless of B. Equality at 1208 for thirty times P plus d requires positive support, b and B both 1208, zero loss, m equal to d and P at most 40.

## 4   What remains

At zero P each correction equals 1540 less e, so m equals B and d equals b. Studies 798 and 799 weight each unordered separated triple by transposition count less the even indicator. Let F count odd weights and A sum magnitudes. Two possibilities still require exclusion.

    m >= 1208    and F >= 404
    m = 0        and d >= 2229    and A >= 1486

Establishing both m at most 1207 and d at most 2228 would suffice for positivity. No such universal upper bounds or decision on existence of the host follow here.

## Scope of verification

Lean deduces the joint conclusion from table and branch inequalities. Series.lean in the collection links table sums, rank, peeling and finite exclusion. The full reduction from the host to these inputs remains in the papers and preceding studies.

Compare possible odd correction counts. For positive odd support include the small-correction condition. For even tables use both table and incidence bounds. Take the lower of the two regimes.

## Conservative bounds by correction count

Compare possible odd correction counts. For positive odd support include the small-correction condition. For even tables use both table and incidence bounds. Take the lower of the two regimes.

           d     positive B       zero B     combined
           0            126          454          126
           1            126          453          126
           2            124          453          124
           3            124          452          124
           4            122          452          122
           5            122          452          122
           6             41          451           41
           8             40          450           40
          50             39          434           39
         100             37          414           37
         400             27          294           27
         800             14          134           14
        1000              7           82            7
        1206              1           69            1
        1207              1           69            1
        1208              0           69            0
        2228              0            1            0
        2229              0            0            0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P800.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S800
    def Branch (P d m b B : Nat) : Prop :=
      (0 < B  /\  1208 <= B  /\  (m <= 4  ->  1858 <= B  /\  126 <= P+m))  \/ 
      (B=0  /\  2229 <= b  /\  4458+m <= 30*P+2*d  /\  2266 <= 5*P+2*d)
    theorem mainBound (P d m b B L : Nat) (p : Branch P d m b B)
        (a : b+L=30*P+d) (c : B <= b) (e : B <= 30*P+m) (n : m <= d)
        (zero : P=0  ->  m=B  /\  d=b) :
        1208+L <= 30*P+d  /\  (d=0  ->  126 <= P)  /\ 
        (d=0  ->  B=0  ->  454 <= P)  /\ 
        (30*P+d=1208  ->  B=1208  /\  b=1208  /\  L=0  /\  m=d  /\  P <= 40)  /\ 
        (P=0  ->  1208 <= m  \/  (m=0  /\  2229 <= d))  /\ 
        (m <= 1207  ->  d <= 2228  ->  0 < P) := by
      unfold Branch at p
      rcases p with h|h <;> omega
    #print axioms mainBound
    end S800

