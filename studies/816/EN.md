# Exterior double contacts force a large twin class

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With zero directions, exterior double contacts give a second-moment lower bound on the largest class of equal active rows. Internal centres increase the required number of row coincidences.

## II   Overlaps and odd corrections

Let H record nonedges with odd even-transport count, B its size and A the host adjacency. Assume positive B with zero D, the binary reading of AH on host edges. Study 656 gives H equal to AH plus HA. Hence all nonzero rows and columns of AH lie in the active set U of H. Write u for its size.

Let q be host degree into U, Q its internal sum, and I the internal sum of q times its predecessor. Exterior points cannot have q one. At q two their two neighbors have identical H rows since the corresponding AH row vanishes. Write t for the largest equal-row class and f for twice the number of exterior double contacts.

    u(t-1) >= f >= 115u-u^2+I-Q

The first inequality uses at most one centre per twin pair. For the second sum the minorant q times three less q for twice the indicator. Exterior first and factorial second moments are 57u less Q and u times its predecessor less Q and I.

If h odd tables have exterior centres, at least twice the difference of B and h ordered pairs are used internally. This term is disjoint from the exterior double contacts.

## Scope of verification

Lean checks the multiplicity inequality and two eliminations. Twin identification uses Study 648.

Test the quadratic minorant of the double-contact indicator and record the slack.

## Slack by exterior contact count

Test the quadratic minorant of the double-contact indicator and record the slack.

      contacts     indicator     lower      gap
             0             0         0        0
             2             2         2        0
             3             0         0        0
             4             0        -4        4
             5             0       -10       10
             6             0       -18       18
             7             0       -28       28
             8             0       -40       40
             9             0       -54       54
            10             0       -70       70
            11             0       -88       88
            12             0      -108      108
            13             0      -130      130
            14             0      -154      154

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P816.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S816
    theorem contact (q : Nat) (h : q != 1) :
        2*q <= q*(q-1)+(if q=2 then 2 else 0) := by
      by_cases c : q <= 2
      * have a : q=0  \/  q=2 := by omega
        rcases a with a|a <;> subst q <;> decide
      * have a := Nat.mul_le_mul_left q (show 2 <= q-1 by omega)
        rw [Nat.mul_comm q 2] at a
        omega
    theorem twins (u t f I Q E G : Nat)
        (a : Q+E=57*u) (b : G+Q+I+u=u*u)
        (c : 2*E <= G+f) (d : f+u <= u*t) :
        115*u+I <= f+u*u+Q  /\  116*u+I <= u*t+u*u+Q := by omega
    #print axioms contact
    #print axioms twins
    end S816

