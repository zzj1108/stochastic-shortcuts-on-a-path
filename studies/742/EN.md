# Shifted mixing with doubled initial weight

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Using the true variance of the two weights excludes every 151-step prefix with at most 1076 initial points at the degree 22 threshold.

## V   Corrections and Petersen counts

Use Y of Study 741 with initial size s and order n equal 3250. Its sum is twice s plus x and squared norm four times s plus x. M acts by 115 on constants and has norm 15 on their orthogonal complement.

    v=2s+x         a=233-4k       G=na-115v
    n ||Y*||^2 = n(4s+x)-v^2

Centre the indicator of X and Y separately. Their pairing through M has lower bound xG divided by n. For positive G and x square and cancel one x to obtain

    x G^2 <= 225(n-x)[n(4s+x)-v^2]

## Why the weights matter

Set k to 22 and x to 151. Even at s equal to 1076 the necessary condition fails. Check every smaller s separately without assuming monotonicity of the quadratic term. The single-weight calculation of Study 690 required 186 steps for its exclusion.

## Scope of verification

Lean checks positive gaps and strict separation for all 1077 sizes.

Fix union size 1227 and locate the first violation, then check every smaller initial size at the principal threshold.

## Prefix exclusions at varying thresholds

Fix union size 1227 and locate the first violation, then check every smaller initial size at the principal threshold.

      k    first x   max seed          positive margin
     13         70       1157             47577985000
     14         76       1151             97622707000
     15         82       1145             81513549000
     16         88       1139              4705519000
     17         96       1131             36046647000
     18        105       1122             68694990000
     19        114       1113             22310925000
     20        125       1102             34211450000
     21        137       1090             21886124000
     22        151       1076             35599642000
     23        166       1061              7774897000
     24        184       1043             31575375000
     25        204       1023             41586675000
     26        226       1001             30500197000

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P742.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S742
    def gap (s : Nat) := 145*3250-115*(2*s+151)
    def mass (s : Nat) := 3250*(4*s+151)-(2*s+151)^2
    abbrev impossible (s : Nat) := 151*(gap s)^2 <= 225*3099*mass s
    theorem checkAll : forall  i : Fin 1077, 0 < gap i.val  /\ 
        (2*i.val+151)^2 <= 3250*(4*i.val+151)  /\  not  impossible i.val := by
      decide +kernel
    theorem cutoff (s : Nat) (small : s <= 1076) (h : impossible s) : False :=
      (checkAll <s,by omega>).2.2 h
    #print axioms checkAll
    #print axioms cutoff
    end S742

