# Elimination across a direction cover

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

At odd degree sum at most 2588 the symmetric direction degree sum is at most 322. Their sum is therefore at most 2910.

## III   Symmetric directions and projections

As in Study 829 there are no exterior direction edges, so T is g plus twice e. Set M to w squared plus 24w. Replace L by M less ten times g to obtain

    10g <= M                 25T <= 5176+2M+3g
    23T+248w <= 10352+2M+7g

Both right sides increase with g. Substitute the floor of M over ten throughout. Study 828 gives sizes zero through 33. For T at least 323 one inequality fails at every size. The stronger inequality changes near 25 and 26, so retaining just one loses precision.

## Boundary of the integer relaxation

The table tests g and e as integers while allowing odd internal incidence sums and ignoring graphicality. It certifies an upper bound for exclusion. A boundary value need not be realized by a graph.

## Scope of verification

Lean eliminates the moment and crossing count and verifies strict bounds for 34 cover sizes.

Enumerate internal degree sums, allow the largest second moment and round the two bounds on crossing edges separately.

## Cover size against direction budget

Enumerate internal degree sums, allow the largest second moment and round the two bounds on crossing edges separately.

        w    best g    best e   T upper
        0         0       103       206
        1         1       104       209
        2         5       103       211
        3         8       103       214
        4        11       103       217
        5        14       103       220
        6        17       103       223
        7        20       103       226
        8        24       103       230
        9        28       103       234
       10        34       102       238
       11        38       102       242
       12        42       102       246
       13        47       102       251
       14        53       101       255
       15        58       101       260
       16        63       101       265
       17        69       101       271
       18        74       101       276
       19        80       101       282
       20        88       100       288
       21        93       100       293
       22       100       100       300
       23       108        99       306
       24       115        99       313
       25       121        99       319
       26       130        96       322
       27       136        92       320
       28       144        87       318
       29       153        82       317
       30       162        77       316
       31       169        73       315
       32       179        68       315
       33       188        63       314

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P830.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S830
    theorem test : forall  i : Fin 34,
        let w := i.val
        let M := w*w+24*w
        5176+2*M+3*(M/10) < 25*323  \/ 
        10352+2*M+7*(M/10) < 23*323+248*w := by decide +kernel
    theorem bound (w g e L R T : Nat) (p : w <= 33) (q : R <= 2588)
        (a : T=g+2*e) (b : L+10*g <= w*w+24*w)
        (c : 25*e+g <= R+L) (d : 23*e+124*w <= 2*R+2*g+L) :
        T <= 322  /\  R+T <= 2910 := by
      have v := test <w,by omega>
      change 5176+2*(w*w+24*w)+3*((w*w+24*w)/10) < 25*323  \/ 
        10352+2*(w*w+24*w)+7*((w*w+24*w)/10) < 23*323+248*w at v
      omega
    #print axioms test
    #print axioms bound
    end S830

