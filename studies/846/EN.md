# Two moment estimates and truncation for large supports

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

At zero directions and P plus m at most 141 there are at most 360 active points. From size 319 onward the partners of all light points of weight at most six occupy at most seven positions.

## V   Copy bounds and zero-copy tests

Set N equal to P plus m. First take the partner set of Study 698 of size w, generated only by active points with no odd correction and at most three real incidences. Each point is covered by copies or is an odd correction endpoint. The sharing estimate gives

    u <= 10N       12u <= 30N+12w       u <= 352+w

For u at least 409 each partner has at least 40 active neighbors as in Study 749. For degrees j from U into the partner set the sum of squares is at most w squared plus 56w. Cauchy gives

    1600w <= uw+56u

Successive u caps of 1410, 767 and 403 give a contradiction. From 319 to 408 generators can only have weight six. Partners see at least 52 active points, so nine need 432 positions. Thus w is at most eight and u at most 360.

## Changing the generators

Now generate W by every two, four and six, irrespective of corrections. Eight partners need 416 less 28 positions, hence the new set has size at most seven. We do not reuse the original sharing argument with the enlarged generators.

## Scope of verification

Lean verifies the iterative bounds and the partner capacity at smaller sizes.

For supports above 408 use each available support cap to bound the partner count again.

## Substitution of support caps

For supports above 408 use each available support cap to bound the partner count again.

        u cap   denominator   w cap    next u
         1410           190     415       767
          767           833      51       403

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P846.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S846
    theorem iterate (u w : Nat) (p : u <= 1410) (q : 12*u <= 4230+12*w)
        (a : 409 <= u  ->  1600*w <= u*w+56*u)
        (b : 319 <= u  ->  u <= 408  ->  w <= 8) : u <= 360 := by
      by_cases h : 409 <= u
      * have c := a h
        have d := Nat.mul_le_mul_right w p
        have e : u <= 767 := by omega
        have f := Nat.mul_le_mul_right w e
        omega
      * omega
    theorem newSet (u v : Nat) (a : u <= 360) (b : 8 <= v  ->  388 <= u) :
        v <= 7 := by omega
    #print axioms iterate
    #print axioms newSet
    end S846

