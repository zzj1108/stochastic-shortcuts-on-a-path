# Forbidden weights and integer certificates for intermediate supports

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With zero directions and support size 260 through 759, there are at least 1858 odd tables. The certificate uses endpoints of forbidden weight intervals to avoid searching hosts.

## III   Supports and weights with zero directions

Assume B below 1858. By Study 696 every positive even degree k satisfies the bound below. Choose a and K to exclude all intervening even degrees. By concavity only a plus two and K minus two need checking.

    1+k(59-k) <= u       k <= a or k >= K

Given a, let W contain active points of q at least 58 minus a. The neighbourhoods in U of any w plus one such points have pairwise intersections at most one. Thus the following inequality certifies the cap w.

    (w+1)(58-a) > u+w(w+1)/2

At u equal to 271 take a four and K 54. Six neighbourhoods cover at least 309 points so w five suffices. Study 727 gives twice B at least 54 times 53 plus four times 213, namely 3714. The remaining inputs give no less. Evenness raises B to 1858.

## Scope of verification

Lean checks gap endpoints, neighbourhood union and pricing for all 500 sizes.

The program scans every even weight and prints one row when parameters change.

## Threshold change points

The program scans every even weight and prints one row when parameters change.

       u   light max   heavy min    W cap    total floor
     260           4          56        5           3776
     271           4          54        5           3714
     309           4          54        6           3812
     319           6          54        6           3852
     343           6          54        7           3894
     365           6          52        7           3880
     388           6          52        8           3920
     409           8          52        8           4004
     414           8          52        9           3972
     451           8          50        9           4022
     455           8          50       10           3988
     491          10          50       11           4082
     510          10          50       12           4108
     529          10          48       12           4092
     546          10          48       13           4112
     565          12          48       14           4140
     585          12          48       15           4172
     599          12          46       15           4142
     616          12          46       16           4164
     631          14          46       17           4178
     639          14          46       18           4164
     661          14          44       18           4172
     665          14          44       19           4144
     689          16          44       21           4152
     693          16          44       22           4124
     713          16          44       23           4160
     715          16          42       23           4098
     732          16          42       24           4124
     739          18          42       27           4026
     742          18          42       28           3996
     754          18          42       29           4002

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P728.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S728
    def a (u : Nat) :=
      if u < 319 then 4 else
      if u < 409 then 6 else
      if u < 491 then 8 else
      if u < 565 then 10 else
      if u < 631 then 12 else
      if u < 689 then 14 else
      if u < 739 then 16 else 18
    def K (u : Nat) :=
      if u < 271 then 56 else
      if u < 365 then 54 else
      if u < 451 then 52 else
      if u < 529 then 50 else
      if u < 599 then 48 else
      if u < 661 then 46 else
      if u < 715 then 44 else 42
    def w (u : Nat) :=
      if u < 309 then 5 else
      if u < 319 then 6 else
      if u < 343 then 6 else
      if u < 388 then 7 else
      if u < 414 then 8 else
      if u < 455 then 9 else
      if u < 491 then 10 else
      if u < 510 then 11 else
      if u < 546 then 12 else
      if u < 565 then 13 else
      if u < 585 then 14 else
      if u < 616 then 15 else
      if u < 631 then 16 else
      if u < 639 then 17 else
      if u < 665 then 18 else
      if u < 689 then 19 else
      if u < 693 then 21 else
      if u < 713 then 22 else
      if u < 732 then 23 else
      if u < 739 then 24 else
      if u < 742 then 27 else
      if u < 754 then 28 else 29
    def v (x : Nat) := 1+x*(59-x)
    def req (u : Nat) := K u*(58-w u)+4*(u-58)
    def ok (u : Nat) := decide (a u+4 <= K u  /\  K u <= 58  /\ 
        u < v (a u+2)  /\  u < v (K u-2)  /\  w u <= 58  /\ 
        2*u+w u*(w u+1) < 2*(w u+1)*(58-a u)  /\  3714 <= req u)
    theorem scan : forall  i : Fin 500, ok (260+i.val)=true := by decide +kernel
    theorem middle (u B : Nat) (l : 260 <= u) (r : u < 760)
        (h : ok u=true  ->  req u <= 2*B) (p : B%2=0) : 1858 <= B := by
      have c := scan <u-260,by omega>
      dsimp only at c
      rw [show 260+(u-260)=u by omega] at c
      have x := h c
      have y := of_decide_eq_true c
      omega
    #print axioms scan
    #print axioms middle
    end S728

