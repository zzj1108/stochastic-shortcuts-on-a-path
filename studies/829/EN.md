# Two-step capacity and grouped costs outside a cover

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Pricing only positive direction degrees gives three simultaneous linear constraints using internal directed edges and an exterior second moment.

## III   Symmetric directions and projections

Let W be the cover of Study 827 of size w. Write g for internal directed D incidences, e for crossing edges, L for the exterior sum of d times d minus one, and j for internal degrees. Directed two-step paths with distinct endpoints in W cannot repeat an ordered pair or share it with a D edge. Either event would give a triangle or quadrangle.

    L + sum j^2 <= w(w-1)       L+10g <= w(w+24)

The first line combines g with the internal falling moment. The second uses nonnegative squared deviations from five. Write S for the sum of k over W and Z and F for exterior sums of d times z and d times f. By Studies 827 and 759,

    2Z+L >= 23e        2F+L >= 25e        S >= g+F

## Two uses of the same budget

Apply Study 763 only on direction-active points. Exterior local costs pay at least e. Thus R reaches S plus e plus Z. Also S plus g plus e reaches 62w. Substitute each lower bound on S separately without duplicating replication charges.

    25e+g <= R+L         23e+124w <= 2R+2g+L

## Scope of verification

Lean derives three restrictions from path capacity and grouped costs. The text proves uniqueness of paths.

List internal degree, its square and the loss from linearization.

## Linear replacement of the internal square

List internal degree, its square and the loss from linearization.

     degree   square    linear    loss
          0        0       -25      25
          1        1       -15      16
          2        4        -5       9
          3        9         5       4
          4       16        15       1
          5       25        25       0
          6       36        35       1
          7       49        45       4
          8       64        55       9
          9       81        65      16
         10      100        75      25
         11      121        85      36
         12      144        95      49
         13      169       105      64
         14      196       115      81
         15      225       125     100

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P829.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S829
    theorem exterior (L w g e S Z F R J : Nat)
        (a : L+J+w <= w*w) (b : 10*g <= J+25*w)
        (c : 23*e <= 2*Z+L) (d : 25*e <= 2*F+L)
        (h : g+F <= S) (i : S+e+Z <= R) (j : 62*w <= S+g+e) :
        L+10*g <= w*w+24*w  /\  25*e+g <= R+L  /\ 
        23*e+124*w <= 2*R+2*g+L := by omega
    #print axioms exterior
    end S829

