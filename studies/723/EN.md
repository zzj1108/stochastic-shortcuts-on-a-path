# An integer moment bound on just 58 vertices

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With zero directions a nonempty odd-table graph has at least 1350 edges. Only 58 points of a cover are needed, without knowing the structure of a minimum cover.

## III   Supports and weights with zero directions

Suppose B is below 1350. Choose 58 points S of local sum at least 58 by Study 722. Let u count U and T directed host edges from S to U. If m counts neighbours in S at each U point then m sums to T. Two S points have at most one common neighbour.

    sum m(m-1) <= 58(57) = 3306

For integers, the product of consecutive integers is nonnegative. Taking j equal to three bounds six times m by the second factorial term plus twelve. Summation gives

    6T <= 3306+12u        T <= 551+2u

H degrees in S sum to at least 3364 minus T. Every other active point contributes two or more. The support size cancels exactly.

    2B >= 3364-T+2(u-58) >= 2697

Thus B reaches 1349 and parity raises this to 1350. If the cover is larger, every such subset permits the same argument.

## Scope of verification

Lean proves the discrete tangent bound and eliminates the chosen slope.

Optimize the integer tangent by support size and retain the uniform slope-six estimate.

## Changing the slope

Optimize the integer tangent by support size and retain the uniform slope-six estimate.

       u    j    q cap    optimized    uniform
     100    6      625         2823       2697
     150    5      780         2768       2697
     200    4      913         2735       2697
     250    4     1038         2710       2697
     300    3     1151         2697       2697
     350    3     1251         2697       2697
     400    3     1351         2697       2697
     450    3     1451         2697       2697
     500    3     1551         2697       2697
     550    2     1651         2697       2697
     600    2     1726         2722       2697
     650    2     1801         2747       2697
     700    2     1876         2772       2697
     750    2     1951         2797       2697
     800    2     2026         2822       2697
     850    2     2101         2847       2697
     900    2     2176         2872       2697
     950    2     2251         2897       2697
    1000    2     2326         2922       2697
    1050    2     2401         2947       2697
    1100    2     2476         2972       2697
    1150    2     2551         2997       2697
    1200    2     2626         3022       2697
    1250    2     2701         3047       2697
    1300    2     2776         3072       2697
    1350    2     2851         3097       2697
    1400    2     2926         3122       2697
    1450    2     3001         3147       2697
    1500    2     3076         3172       2697

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P723.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S723
    theorem tangent (m j : Int) :
        2*j*m <= m*(m-1)+j*(j+1) := by
      have a : 0 <= (m-j)*(m-j-1) := by
        by_cases b : m <= j
        * exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        * exact Int.mul_nonneg (by omega) (by omega)
      rw [show m-j-1=m-(j+1) by omega,Int.sub_mul,Int.mul_sub,
        Int.mul_sub,Int.mul_add,Int.mul_one,Int.mul_comm m j] at a
      rw [Int.mul_sub,Int.mul_one,Int.mul_assoc]
      omega
    theorem floor (u T B : Nat) (a : 6*T <= 3306+12*u)
        (b : 3364+2*u <= 2*B+T+116) (p : B%2=0) :
        1350 <= B := by omega
    #print axioms tangent
    #print axioms floor
    end S723

