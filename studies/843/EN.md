# Heavy columns missed by the partner set

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

A nonempty zero-direction support from 260 through 318 contains at least 55 heavy points. No forest hypothesis is needed on the partners.

## V   Copy bounds and zero-copy tests

Call weights two and four light, and write G for heavy columns. Study 696 requires u at least 319 for even weights from six to 52, so heavy weights reach 54. Every member of the union W of H partners of lights has at least 54 active neighbors. Seven require 357 positions, so W has at most six members.

If G lies inside W, every H edge meets W. With empty directions the small-cover rigidity of Study 665 forces H empty. So some heavy x lies outside W.

## From one point to the whole heavy set

Such x has no light partner or it would belong to W. At least 54 distinct partners belong to G, giving 55 with x itself. No disjointness of W and G is assumed.

    10(P+m) >= 4u+5 card(G) >= 4u+275

Heavy columns cost at least nine. At u from 287 onward the bound exceeds 1410. The shorter interval needs a further restriction.

## Scope of verification

Lean verifies the weight gap, partner size and cost of a heavy column beyond the cover.

List even weights from two to 56 and minimum support from Study 696.

## Weights and required support

List even weights from two to 56 and minimum support from Study 696.

      weight   support floor   allowed at 318
           2             115                1
           4             221                1
           6             319                0
           8             409                0
          10             491                0
          12             565                0
          14             631                0
          16             689                0
          18             739                0
          20             781                0
          22             815                0
          24             841                0
          26             859                0
          28             869                0
          30             871                0
          32             865                0
          34             851                0
          36             829                0
          38             799                0
          40             761                0
          42             715                0
          44             661                0
          46             599                0
          48             529                0
          50             451                0
          52             365                0
          54             271                1
          56             169                1

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P843.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S843
    theorem gap : forall  i : Fin 24, let k := 6+2*i.val
        319 <= 1+k*(59-k) := by decide +kernel
    theorem heavy (u w h N : Nat) (p : u <= 318)
        (r : 7 <= w  ->  357 <= u) (b : w <= 29  ->  55 <= h)
        (c : 4*u+5*h <= 10*N) :
        w <= 6  /\  55 <= h  /\  (287 <= u  ->  142 <= N) := by omega
    #print axioms gap
    #print axioms heavy
    end S843

