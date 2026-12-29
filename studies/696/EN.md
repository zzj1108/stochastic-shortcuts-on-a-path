# An odd-neighbourhood bound retaining the original column

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a regular graph of diameter two and girth five we bound the union of any set with its odd neighbourhood. For degree 57 this enlarges the forbidden column weights when directions vanish, excluding weight 56 on supports smaller than 169.

## 1   A bound for arbitrary sets

Let the degree be r. For a k-set F write m(v) for the number of neighbours in F and O for the vertices with odd m. Let e count edges induced by F. Count directed two-step paths by endpoints. Each ordered pair of distinct nonadjacent endpoints occurs once.

    sum m = rk       sum m(m-1) = k(k-1)-2e
    card(O) >= rk-k(k-1)+2e

The second line uses that the odd indicator dominates m minus the product of m and its predecessor. There is equality for zero, one and two, and the bound is immediate above two. Dropping internal edges here would cause a loss at the next step.

## 2   The same parameter pays for the intersection

Each point of F in O has at least one internal neighbour, so intersection size is at most twice e. The saved term pays for the intersection when forming the union, yielding

    card(F union O) >= k(r+2-k)

Equality requires all m at most two and all internal degrees at most one. Conversely these conditions suffice. For two adjacent vertices the disjoint neighbourhoods contain the original pair and have combined size twice r.

## 3   Returning to odd-table columns

On a hypothetical Moore graph of degree 57 let H be the odd-table graph with active set U of size u. With zero directions, Studies 655 and 656 give H equal to AH plus HA. Both axes of AH are therefore supported in U. Take F to support a nonempty column x of H. Then O supports column x of AH.

Both avoid x, the first by zero diagonal and the second because H contains only nonedges. Restoring x gives the constraint below for positive even k.

    u >= 1+k(59-k)

Below 115 all active columns weigh at least 58. Below 169 only two is added as a light option. Below 221 the options are two or at least 56. Below 319 all weights from six through 52 are excluded.

## 4   Checks and scope

Lean checks elimination from path counts and all relevant even weights. The independent program tests every subset up to size five in the degree-three and degree-seven examples. The set lemma needs no odd tables. Projection is used when adding the root and restricting to U.

## Joint support floors for even weights

Compare projection alone with the bound retaining the original column.

       k      old     joint    gain
       2      113       115       2
       4      217       221       4
       6      313       319       6
       8      401       409       8
      10      481       491      10
      12      553       565      12
      14      617       631      14
      16      673       689      16
      18      721       739      18
      20      761       781      20
      22      793       815      22
      24      817       841      24
      26      833       859      26
      28      841       869      28
      30      841       871      30
      32      833       865      32
      34      817       851      34
      36      793       829      36
      38      761       799      38
      40      721       761      40
      42      673       715      42
      44      617       661      44
      46      553       599      46
      48      481       529      48
      50      401       451      50
      52      313       365      52
      54      217       271      54
      56      113       169      56
      58        1        59      58

## Set tests on smaller graphs

Check all subsets of size at most five, without the extra root position.

       d   k      tested    union    bound
       3   1          10        4        4
       3   2          45        6        6
       3   3         120        6        6
       3   4         210        4        4
       3   5         252        6        0

## Set tests on smaller graphs

Check all subsets of size at most five, without the extra root position.

       d   k      tested    union    bound
       7   1          50        8        8
       7   2        1225       14       14
       7   3       19600       18       18
       7   4      230300       20       20
       7   5     2118760       20       20

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P696.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S696
    theorem position (k a i e pairs u : Nat)
        (odd : 57*k <= a+pairs)
        (paths : pairs+2*e+k <= k*k)
        (inter : i <= 2*e) (union : 1+a+k <= u+i) :
        1+59*k <= u+k*k := by omega
    theorem gap : forall  n : Fin 30, let k := 2*n.val
        (0 < k  ->  k < 58  ->  115+k*k <= 1+59*k)  /\ 
        (2 < k  ->  k < 58  ->  169+k*k <= 1+59*k)  /\ 
        (4 <= k  ->  k < 56  ->  221+k*k <= 1+59*k)  /\ 
        (6 <= k  ->  k < 54  ->  319+k*k <= 1+59*k)  /\ 
        (8 <= k  ->  k <= 18  ->  409+k*k <= 1+59*k) := by decide +kernel
    theorem alternatives (k u : Nat) (p : 0 < k) (q : k%2=0)
        (h : 1+59*k <= u+k*k) :
        (u < 115  ->  58 <= k)  /\  (u < 169  ->  k=2  \/  58 <= k)  /\ 
        (u < 221  ->  k=2  \/  56 <= k)  /\  (u < 319  ->  k <= 4  \/  54 <= k)  /\
         
        (u < 409  ->  k <= 6  \/  18 < k) := by
      by_cases b : k < 58
      * have a := gap <k/2, by omega>
        dsimp only at a
        rw [show 2*(k/2)=k by omega] at a
        omega
      * omega
    #print axioms position
    #print axioms gap
    #print axioms alternatives
    end S696

