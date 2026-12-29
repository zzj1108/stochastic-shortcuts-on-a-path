# A bound of 142 below 165 active vertices

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Positive odd support of size below 165 with zero directions requires at least 142 copies plus odd corrections.

## II   Overlaps and odd corrections

Let N equal P plus m. By Study 696 every positive column weight k satisfies one plus k times the difference of 59 and k at most u. Below 165 only two or at least 58 remain. Study 818 handles the all-heavy case.

With weight-two columns, each partner has at least 56 active neighbors. Three such neighborhoods cover at least 165 vertices, so all light vertices share exactly two partners. Study 819 and the centre and incidence estimates of Study 747 give the following, with l the light count.

    114+2l <= u          10u-6l <= 10N
    680u+18048 <= 3u^2+300N+17m+460l
    29u-28l <= B <= 30N-29m

Suppose N is at most 141. The first two inequalities yield u at most 152. Inserting the light cap in the last line gives m at most 32. The middle line requires

    450u+1968 <= 3u^2+17m

Yet three times u squared less 450u is at most 912 and seventeen times m at most 544. Their sum stays below 1968.

## Scope of verification

Lean checks integer elimination in the weight-two case. Study 818 covers the absence of such rows.

Enumerate supports and light counts at a combined budget of 141. Report the minimum contradictory margin in each interval of five.

## Minimum slack with two partners

Enumerate supports and light counts at a combined budget of 141. Report the minimum contradictory margin in each interval of five.

       first    last    feasible sizes   least gap
         115     119                 6       12789
         120     124                19       11198
         125     129                31        9934
         130     134                44        8043
         135     139                56        6479
         140     144                61        4288
         145     149                34        2424
         150     154                 7         852
         155     159                 0           -
         160     164                 0           -

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P820.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S820
    theorem light (u l N m B : Nat) (x : 114+2*l <= u)
        (p : 10*u <= 10*N+6*l) (a : 29*u <= B+28*l) (b : B+29*m <= 30*N)
        (h : 680*u+18048 <= 3*(u*u)+300*N+17*m+460*l) :
        142 <= N := by
      by_cases n : N <= 141
      * have e : u <= 152 := by omega
        have f : m <= 32 := by omega
        have g := Nat.mul_le_mul_left u e
        rw [Nat.mul_comm u 152] at g
        omega
      * omega
    #print axioms light
    end S820

