# A connected remainder and the endpoint bound of 1077

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With even tables, departure endpoints plus those of departure degree at least 22 total at least 1077. Near equality restricts both nonzero boundary rows and peeling length.

## V   Corrections and Petersen counts

All e are even. Let S be departure endpoints, s their number, and j the count with departure degree at least 22. Consider only s at most 1076. Remove S then peel to minimum degree 22 by Study 742, taking at most 150 steps x.

At least 2024 vertices remain. If disconnected, a smallest component has size a at least one plus 22 squared since two neighbourhood layers do not collide. The others have size b at least 1012. With no cross edge, centring twice adjacency plus the identity requires

    115^2 ab <= 225(3250-a)(3250-b)

Even the two lower endpoints violate this, proving connectivity.

## Three sources of slack near equality

After the common ratio is removed on the connected remainder by Study 672, each nonzero boundary row needs 22 distinct departure partners. Write h for this row count and R for rank. The lower bound of Studies 681 and 683 and the row-support bound give

    1227 <= R <= s+x+h         h <= j
    s+j-1077 = (150-x)+(j-h)+(s+x+h-1227)

Thus if s is below 1077 and the sum equals 1077, all 150 steps are necessary, every high row participates and rank equals 1227.

## Scope of verification

Lean checks separation by mixing and total slack from the two rank bounds.

At fixed count excess enumerate peel lengths and unused high-degree rows.

## Available slack for boundary rows

At fixed count excess enumerate peel lengths and unused high-degree rows.

     excess   min steps    max unused    feasible pairs
          0         150             0                 1
          1         149             1                 3
          2         148             2                 6
          3         147             3                10
          4         146             4                15
          5         145             5                21
          6         144             6                28
          7         143             7                36
          8         142             8                45
          9         141             9                55
         10         140            10                66
         11         139            11                78
         12         138            12                91
         13         137            13               105
         14         136            14               120

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P743.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S743
    theorem connected (a b : Nat) (x : 485 <= a) (y : 1012 <= b)
        (h : 13225*(a*b) <= 225*((3250-a)*(3250-b))) : False := by
      have c := Nat.mul_le_mul x y
      have d := Nat.mul_le_mul (show 3250-a <= 2765 by omega) (show 3250-b <= 2238 
        by omega)
      omega
    theorem rows (s j x h R : Nat) (p : x <= 150) (q : h <= j)
        (l : 1227 <= R) (u : R <= s+x+h) :
        1077 <= s+j  /\  s+j-1077=(150-x)+(j-h)+(s+x+h-1227)  /\ 
        (s+j=1077  ->  x=150  /\  h=j  /\  R=1227) := by omega
    #print axioms connected
    #print axioms rows
    end S743

