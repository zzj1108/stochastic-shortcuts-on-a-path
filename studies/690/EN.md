# Shifted mixing for nested deletions and the even-branch bound of 417

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Suppose the count of even permutations is even on every transport table. If P counts induced Petersen copies and d counts nonzero exchange corrections, five times P plus twice d is at least 2084. In particular zero corrections then force P at least 417.

## 1   Centering the nonprincipal spectrum

Host adjacency A has nonprincipal eigenvalues seven and negative eight. Set B to twice A plus the identity. On constants it has eigenvalue 115 and elsewhere the two signs of 15. For nested sets X contained in T write x,t for their sizes. Let e(X,T) count oriented edges from X into T and put n equal to 3250.

    [n(2e(X,T)+x)-115xt]^2 <= 225 x(n-x)t(n-t)

Center both indicators and apply the operator norm. The extra x from the identity must be kept because peeled vertices lie in the final deletion set.

## 2   Retaining a sufficiently large connected part

Let s count deviation endpoints and j count those of exceptional degree at least 22. If s reaches 1042 the desired bound on s plus j is immediate. Otherwise delete these s vertices and peel remaining degree below 22. If another 186 deletions occur, take them as X and their union with the initial endpoints as T.

Each peeled vertex already has at least 36 neighbors in T. Substitute and cancel x to obtain

    186(73n-115t)^2 <= 225(3064)t(n-t)       t <= 1227

Even at 1227 the left side strictly exceeds the right. At most 185 additional deletions leave at least 2024 vertices. In a disconnected remainder a smallest component has at least 485 vertices by girth and minimum degree, with at least 1012 remaining. This violates the no-edge bound of Study 671.

## 3   Using high degrees in the rank bound

All remaining vertices are good. Choose the common ratio of Study 672. Every nonzero boundary row needs at least 22 exceptional partners, so there are at most j. Studies 681 and 683 guarantee rank at least 1227. Combining gives

    1227 <= rank R <= s+185+j       s+j >= 1042

By the local allocation of Study 689, ten times P plus four times d is at least 4168. Divide by two and round upward at zero d. For nonzero corrections Study 688 also applies in this branch.

## 4   Certificates

Lean checks the worst endpoint of the shifted estimate, peeling and copy elimination. The program compares both estimates at several thresholds and scans every s. The spectral and incidence arguments are in the text.

## Shifted and unshifted bounds

Fix union size 1227 in both estimates and compare first impossible deletion counts.

        k    plain  shifted    floor             gap
       15      103       89     1139     20216605500
       16      113       97     1131     10674956500
       17      124      107     1121     15435719000
       18      138      118     1110     11268182250
       19      153      131     1097     10002707000
       20      171      146     1082      5660983250
       21      192      164     1064      4373196750
       22      218      186     1042      8114993250
       23      249      212     1016      6957752750
       24      287      243      985       472446000
       25      333      283      945      5402371000
       26      392      332      896      3844382750
       27      466      394      834       895079250

## Endpoint scan

Recompute 1042 support sizes. Show the margin and required high-degree count.

        s      t             margin    need
        0    186      8273878548000    1042
       80    266      7396547028000     962
      160    346      6559525908000     882
      240    426      5762815188000     802
      320    506      5006414868000     722
      400    586      4290324948000     642
      480    666      3614545428000     562
      560    746      2979076308000     482
      640    826      2383917588000     402
      720    906      1829069268000     322
      800    986      1314531348000     242
      880   1066       840303828000     162
      960   1146       406386708000      82
     1040   1226        12779988000       2
     1041   1227         8114993250       1

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P690.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S690
    theorem growth (s t : Nat) (h : s <= t) (l : t <= 1625) :
        s*(3250-s) <= t*(3250-t) := by
      have e := Nat.mul_le_mul_left (t-s) (show s+t <= 3250 by omega)
      have w := Nat.mul_le_mul_right s h
      have z := Nat.mul_le_mul_right t h
      have p := Nat.mul_le_mul_right 3250 h
      simp only [Nat.mul_add,Nat.sub_mul,Nat.mul_comm s t] at e w z
      rw [Nat.mul_sub,Nat.mul_sub t 3250 t]
      omega
    theorem cutoff (t : Nat) (small : t <= 1227)
        (e : 186*(73*3250-115*t)^2 <= 225*3064*(t*(3250-t))) : False := by
      have a := growth t 1227 small (by decide)
      have b : 73*3250-115*1227 <= 73*3250-115*t := by omega
      have c := Nat.mul_le_mul b b
      rw [Nat.pow_two] at e
      omega
    theorem endpoint (s j : Nat)
        (peel : s <= 1041  ->  exists  x r : Nat,
          (186 <= x  ->  186*(73*3250-115*(s+186))^2 <=
            225*3064*((s+186)*(3250-(s+186))))  /\ 
            1227 <= r  /\  r <= s+x+j) : 1042 <= s+j := by
      by_cases a : s <= 1041
      * obtain <x,r,u,v,w> := peel a
        by_cases b : 186 <= x
        * exact (cutoff _ (by omega) (u b)).elim
        * omega
      * omega
    theorem copies (s j P d : Nat)
        (a : 1042 <= s+j) (p : 4*(s+j) <= 10*P+4*d) :
        2084 <= 5*P+2*d  /\  (d=0  ->  417 <= P) := by omega
    #print axioms growth
    #print axioms cutoff
    #print axioms endpoint
    #print axioms copies
    end S690

