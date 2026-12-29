# A cyclic partner set forces all light columns to have weight two

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For support sizes from 260 to 286 a cyclic partner set forces at least 275 active points. Even a light point on the cycle must have weight two.

## V   Copy bounds and zero-copy tests

In Study 843 the partner union W now has at most five points, as six neighborhoods of size 54 need 309 positions. A cycle forces W to be an induced pentagon. An outside point touches at most one of its vertices, by girth.

With zero directions each light point can pair its partners by common center. Each pair is nonadjacent on the cycle, with center the intermediate cycle point. For an outside light there is only one available center and only two cycle neighbors there. Thus weight is at most two.

## Why internal roots are restricted too

For a light on W only the two nonneighbors on the cycle can be H partners. Positive even weight therefore forces two everywhere. Every member of W is used by a light and thus has at least 56 active neighbors. Adjacent vertices have disjoint neighborhoods, so only five pairs can overlap.

    u >= 5(56)-5 = 275

The union is over all lights. Exterior lights alone need not use every cycle position.

## Scope of verification

Lean checks position and pairing capacities. The program tests the possible centers on and off a pentagon.

Internal roots exclude themselves and both neighbors. An external root can pair through only one cycle vertex.

## Usable pairs on the pentagon

Internal roots exclude themselves and both neighbors. An external root can pair through only one cycle vertex.

       position  root/center   pairs    max disjoint
         inside            0       0               0
         inside            1       0               0
         inside            2       0               0
         inside            3       0               0
         inside            4       0               0
        outside            0       1               1
        outside            1       1               1
        outside            2       1               1
        outside            3       1               1
        outside            4       1               1

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P844.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S844
    theorem light (k : Nat) (p : 0 < k) (q : k%2=0)
        (r : k <= 5-3  \/  k/2 <= 1) : k=2 := by omega
    theorem cycle (u w : Nat) (a : u <= 286) (b : 6 <= w  ->  309 <= u)
        (c : 5 <= w) (d : w=5  ->  5*56 <= u+5) :
        w=5  /\  275 <= u := by omega
    #print axioms light
    #print axioms cycle
    end S844

