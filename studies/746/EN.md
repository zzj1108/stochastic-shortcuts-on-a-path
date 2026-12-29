# External centres and allocation of surplus incidences

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Surplus copies at internal centres share one allowance with external centre incidences, converting a second moment to a constraint on support, odd pairs and corrections.

## V   Corrections and Petersen counts

Keep zero directions. Write u for active size, B for odd pairs, h for assignments outside U, I for the sum of q times its predecessor over U. Let g count internal vertices with q at least 56. Study 697 gives

    I+h+58u <= u^2

Exterior vertices cannot have a single active neighbour, receive nothing at two, and otherwise receive at most q times q minus two. Their second moment less their first therefore pays for h.

## Reserving mandatory incidences first

Reserve at most ten units per active vertex, totalling A. Require actual copies to pay reserves at vertices untouched by odd corrections. Their complement has at most m vertices since the odd correction graph is even, so at most ten times m reserves there. Let J sum internal excess above ten and T count exterior incidences.

    A+J+T <= 10(P+m)           h <= 3T+m

Sum Study 745 internally, charging at most m odd corrections. After using the moment inequality each T yields at most 21 and each J yields 30. Bounding both by 30 gives

    10B+9024g+90u+30A <= 3u^2+300(P+m)+17m

Using the full m allowance twice only weakens this estimate.

## Scope of verification

Lean eliminates the centre moment, internal and external capacities and the shared allowance.

At each integer allowance enumerate internal and external splits and retain both extreme gains.

## Splitting the common budget

At each integer allowance enumerate internal and external splits and retain both extreme gains.

      slack     minimum   maximum    optimal external
          0           0         0                  0
          1          21        30                  0
          2          42        60                  0
          3          63        90                  0
          4          84       120                  0
          5         105       150                  0
          6         126       180                  0
          7         147       210                  0
          8         168       240                  0
          9         189       270                  0
         10         210       300                  0
         11         231       330                  0
         12         252       360                  0
         13         273       390                  0
         14         294       420                  0
         15         315       450                  0
         16         336       480                  0
         17         357       510                  0
         18         378       540                  0
         19         399       570                  0
         20         420       600                  0
         21         441       630                  0
         22         462       660                  0
         23         483       690                  0
         24         504       720                  0
         25         525       750                  0
         26         546       780                  0
         27         567       810                  0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P746.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S746
    theorem combine (I h u g J T A P m B : Nat)
        (a : I+h+58*u <= u*u) (b : A+J+T <= 10*(P+m))
        (c : h <= 3*T+m) (d : 10*B+9024*g <= 10*h+3*I+84*u+30*J+10*m) :
        10*B+9024*g+90*u+30*A+9*T <= 3*(u*u)+300*(P+m)+17*m := by omega
    #print axioms combine
    end S746

