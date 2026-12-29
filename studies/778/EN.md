# Forty-two additional odd pairs at the minimum fixed cut

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With asymmetric directions and a 58-point side, at least 1666 odd pairs are necessary. The cut alone yields 1624.

## III   Global bounds and odd corrections

Let s be B above 1624, t outgoing odd directions, a witnessed second-layer vertices and n nonzero third-layer projections. Study 775 bounds incoming directions and Studies 776 and 777 bound outgoing ones.

    3248 <= 5t+18s         t <= 2a+8s
    27a <= 29n             56n <= 116s

At s at most 40 the last three inequalities give n at most 82, a at most 88 and t at most 496. The first requires t at least 506. As B is even s reaches 42.

## Limit of the relaxation

With s equal to 42, n equal to 87, a equal to 93 and t equal to 500 all four inequalities hold. This integer witness omits host adjacency and transports, so it only limits deductions from these four inequalities.

## Scope of verification

Lean eliminates the aggregate constraints from the three layers.

Enumerate integer surplus and compute the outgoing range from both sides with parity.

## First overlap of orientation bounds

Enumerate integer surplus and compute the outgoing range from both sides with parity.

      surplus   min out    max out     feasible
           0       650          0        False
           4       636         48        False
           8       621         98        False
          12       607        146        False
          16       592        198        False
          20       578        248        False
          24       564        296        False
          28       549        348        False
          32       535        396        False
          36       520        446        False
          40       506        496        False
          42       499        522         True
          44       492        546         True
          48       477        596         True
          52       463        644         True
          56       448        696         True

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P778.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S778
    theorem cut (B s a t n : Nat) (e : B=1624+s) (h : B%2=0)
        (p : 3248 <= 5*t+18*s) (q : t <= 2*a+8*s)
        (r : 27*a <= 29*n) (u : 56*n <= 116*s) : 1666 <= B := by omega
    theorem limit : 3248 <= 5*500+18*42  /\  500 <= 2*93+8*42  /\ 
        27*93 <= 29*87  /\  56*87 <= 116*42 := by decide
    #print axioms cut
    #print axioms limit
    end S778

