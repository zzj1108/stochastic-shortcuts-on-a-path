# Local parity of negative pentagons and a boundary covering obstruction

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Assume every table is even and at most 1065 nonedges deviate from 1540. For a symmetric signing the common ratio on the connected core of Study 671 is divisible by four. Counting pentagons twice at each incident vertex converts a congruence into a weighted covering problem.

## 1   Parity at one vertex

For a real symmetric signing G let a(xy) be the number of negative pentagons through xy. Study 668 gives the ratio

    Q(xy)/G(xy)=3136-2a(xy)

Fix a vertex w. Summing a over its 57 incident edges counts every negative pentagon at w twice and gives an even number. If all the ratios were two modulo four, all 57 terms would be odd, a contradiction.

## 2   From a discrepant edge to the entire core

Let b be the number of exceptional pairs and s their endpoint count, at most b by Study 666. Choose the connected good core E of Study 671 with complement size t at most s plus 73. Its internal ratios have a common value h by Study 672. Suppose h is two modulo four.

For each w in E Section 1 allows selection of an exterior neighbor v whose edge ratio differs from h. Write r(v) for exceptional degree. The pointwise injection of Study 672 makes r(v) at least the internal degree of w. Each v is selected at most 57 times.

Reserve one exceptional degree unit per active endpoint, leaving twice b minus s units. Thus

    sum_{w in E} (deg_E(w)-1) <= 57(2b-s)

## 3   Keeping the original endpoint count

Apply mixing from Study 671 to E and its complement. The cut has at most 65 times the size product divided by 3250 edges. The internal ordered count is at least 57 times the core size minus this cut. Consequently

    (3250-t)(2800-t) <= 2850(2b-s)

The left side decreases with t in range. Put t equal to s plus 73 and b equal to 1065. Writing x for 1065 minus s, the left side minus the right side becomes

    (2112+x)(1662+x)-2850(1065+x) = 474894+924x+x^2

This is strictly positive for every nonnegative x, a contradiction. Since the ratio is even, only multiples of four remain.

## 4   Reproducibility

Lean proves the parity of a list of odd counts, the contradiction at degree 57 and parameter elimination. The program enumerates all 32768 signings of the cubic Petersen graph for the local check and scans every endpoint size at degree 57. The skew case already has zero internal ratio.

## Every signing in degree three

Check even incidence of edges with odd negative pentagon count at each vertex.

     edges      signings
         0          2048
         8         30720

## Infeasibility margin for boundary coverage

Fix the deviation budget at 1065 and test every initial endpoint count.

        s     t         low        high     margin
        0    73     8663679     6070500    2593179
       75   148     8226504     5856750    2369754
      150   223     7800579     5643000    2157579
      225   298     7385904     5429250    1956654
      300   373     6982479     5215500    1766979
      375   448     6590304     5001750    1588554
      450   523     6209379     4788000    1421379
      525   598     5839704     4574250    1265454
      600   673     5481279     4360500    1120779
      675   748     5134104     4146750     987354
      750   823     4798179     3933000     865179
      825   898     4473504     3719250     754254
      900   973     4160079     3505500     654579
      975  1048     3857904     3291750     566154
     1050  1123     3566979     3078000     488979
     1065  1138     3510144     3035250     474894

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P673.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S673
    theorem parity (a h : Int) (ratio : h=3136-2*a)
        (bad : h%4=2) : a%2=1 := by omega
    theorem oddValency (xs : List Int)
        (h : forall  x  in  xs, x%2=1) :
        xs.sum%2=(xs.length:Int)%2 := by
      induction xs with
      | nil => simp
      | cons x t ih =>
        have e := h x (by simp)
        have f := ih (fun y a => h y (by simp [a]))
        simp only [List.sum_cons,List.length_cons]
        omega
    theorem localObstruction (xs : List Int) (len : xs.length=57)
        (pairs : xs.sum%2=0) (h : forall  x  in  xs, x%2=1) : False := by
      have e := oddValency xs h
      omega
    theorem excess (x : Nat) :
        2850*(1065+x) < (2112+x)*(1662+x) := by
      simp only [Nat.mul_add,Nat.add_mul]
      omega
    theorem exclusion (s t b : Nat) (a : s <= b) (c : b <= 1065)
        (p : t <= s+73)
        (flow : (3250-t)*(2800-t) <= 2850*(2*b-s)) : False := by
      have l := Nat.mul_le_mul (show 2112+(1065-s) <= 3250-t by omega)
        (show 1662+(1065-s) <= 2800-t by omega)
      have m := excess (1065-s)
      omega
    #print axioms parity
    #print axioms oddValency
    #print axioms localObstruction
    #print axioms excess
    #print axioms exclusion
    end S673

