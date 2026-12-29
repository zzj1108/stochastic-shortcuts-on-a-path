# A large connected core after 1065 vertex deletions

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a graph with parameters (3250,57,0,1), delete at most 1065 arbitrary vertices and iteratively remove vertices with remaining degree below 13. We prove at most 73 further deletions are needed and the resulting induced graph is connected. No internal structure of the initial deletion set is required.

## 1   Mixing with overlapping sets

Let n be 3250. For sets X and T of sizes x and t let e(X,T) count ordered adjacent pairs starting in X and ending in T. The sets may overlap, so edges internal to the intersection count in both directions.

By the spectrum in Study 670 the operator norm off constants is eight. Subtract the mean from each indicator. Its squared norm is the set size times its complement fraction. Expanding the inner product and using Cauchy gives

    (n e(X,T)-57xt)^2 <= 64 x(n-x)t(n-t)

## 2   The first 74 steps

Let the initial set S have size s. If 74 steps are reached, let X be the first 74 removed vertices and T its union with S. At selection a vertex has at most 12 neighbors remaining, hence at least 45 neighbors already belong to the final T.

    x=74      t=s+74 <= 1139      e(X,T) >= 45x
    74(45n-57t)^2 <= 64(n-74)t(n-t)

The parenthesis is positive and decreases with t. The right side increases below half the order. Even at t equal to 1139 the left side strictly exceeds it. This rules out the first passage for every choice of removals.

## 3   Connectivity also uses the degree floor

At termination at least 2112 vertices remain and every component has minimum degree at least 13. Triangle and quadrangle exclusion give at least 13 and 156 distinct vertices in the first and second layers from a root. Each component therefore contains at least 170 vertices.

If disconnected take a smallest component and the remaining vertices with sizes a and b. There are no edges between the two sets, a is at least 170 and b at least 1056. Cancel positive factors in the mixing inequality to obtain

    3249ab <= 64(3250-a)(3250-b)

The smallest allowed parameters already violate this inequality and enlarging either set increases the contradiction. The remainder is connected.

## 4   Parameters for signed matrices

Peeled vertices need not be exceptional endpoints. We retain the original s and final deletion size t separately for deviation degree and matrix row counts. The choice of 13 balances these costs.

Lean proves the numerical mixing contradiction, deletion bound and component exclusion. The program varies the degree threshold and enumerates allowed t. The spectral inequality and two-layer count are proved in the text.

## First contradictions at different peeling levels

Start with 1065 vertices. The last column preserves the strict gap after clearing denominators.

       k  first  bound  minComp    half             gap
       6     44   1108       37    1071      5216603340
       7     47   1111       50    1069      5144043580
       8     50   1114       65    1068      1974131250
       9     54   1118       82    1066      4399824390
      10     58   1122      101    1064      2828008170
      11     63   1127      122    1061      4697869020
      12     68   1132      145    1059      1901935620
      13     74   1138      170    1056       708132490
      14     82   1146      197    1052      4985198530
      15     90   1154      226    1048      2343266250
      16    100   1164      257    1043      1639462500
      17    112   1176      290    1037       240912880
      18    128   1192      325    1029      1687096320
      19    148   1212      362    1019       642875220
      20    177   1241      401    1004      1204890180
      21    224   1288      442     981       601542240

## A fixed set of 74 peeled vertices

Every possible union size is checked. Samples and the boundary are listed.

        t       gap     variance        difference
      100    140550       315000     1397790225000
      200    134850       610000     1221663625000
      300    129150       885000     1054410825000
      400    123450      1140000      896031825000
      500    117750      1375000      746526625000
      600    112050      1590000      605895225000
      700    106350      1785000      474137625000
      800    100650      1960000      351253825000
      900     94950      2115000      237243825000
     1000     89250      2250000      132107625000
     1100     83550      2365000       35845225000
     1134     81612      2399544        5137460640
     1135     81555      2400525        4249820250
     1136     81498      2401504        3363067240
     1137     81441      2402481        2477201610
     1138     81384      2403456        1592223360
     1139     81327      2404429         708132490

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P671.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S671
    theorem growth (s t : Nat) (h : s <= t) (l : t <= 1625) :
        s*(3250-s) <= t*(3250-t) := by
      have e := Nat.mul_le_mul_left (t-s) (show s+t <= 3250 by omega)
      have w := Nat.mul_le_mul_right s h
      have z := Nat.mul_le_mul_right t h
      have p := Nat.mul_le_mul_right 3250 h
      simp only [Nat.mul_add,Nat.sub_mul,Nat.mul_comm s t] at e w z
      rw [Nat.mul_sub,Nat.mul_sub t 3250 t]
      omega
    theorem obstruction (t : Nat) (cap : t <= 1139)
        (mix : 74*(45*3250-57*t)^2 <= 64*(3250-74)*(t*(3250-t))) :
        False := by
      have u := growth t 1139 cap (by decide)
      have p : 45*3250-57*1139 <= 45*3250-57*t := by omega
      have q := Nat.mul_le_mul p p
      simp only [Nat.pow_two] at mix
      omega
    theorem peel (s removed : Nat) (bound : s <= 1065)
        (stop : 74 <= removed  ->  74*(45*3250-57*(s+74))^2 <=
            64*(3250-74)*((s+74)*(3250-(s+74)))) :
        removed <= 73  /\  s+removed <= 1138 := by
      by_cases b : 74 <= removed
      * exact (obstruction _ (by omega) (stop b)).elim
      * omega
    theorem connected (a b : Nat) (ga : 170 <= a) (gb : 1056 <= b)
        (absence : 3249*a*b <= 64*(3250-a)*(3250-b)) : False := by
      have lo := Nat.mul_le_mul (Nat.mul_le_mul_left 3249 ga) gb
      have hi := Nat.mul_le_mul
        (show 64*(3250-a) <= 64*(3250-170) by omega)
        (show 3250-b <= 3250-1056 by omega)
      omega
    #print axioms growth
    #print axioms obstruction
    #print axioms peel
    #print axioms connected
    end S671

