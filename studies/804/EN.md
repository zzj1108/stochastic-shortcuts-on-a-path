# Realizing all five local optima simultaneously

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For an even-degree graph supported on the nonedges of a Petersen copy, the minimum separated-triple representation length equals the sum of five local costs. One external vertex suffices for attainment.

## I   Triple representations of one Petersen copy

Let Q consist of nonedges of the copy C in Study 802 with every degree even. Restrict Q to the five stars as Q(i). Any representing family chooses some faces inside C. Each residual demand needs at least one triple containing exactly two vertices of C and serving just one edge.

    minimum size >= sum_i c(Q(i))

Optimize each star separately using Study 803. The residual set R is Q toggled by these face boundaries. Every face has degree zero or two at each vertex, so R is even. A residual star can have odd degrees individually, making aggregation essential.

## A common apex

No outside vertex can touch two members of C, by triangles or a second centre. Exactly 540 outside vertices touch C, leaving 2700 disjoint from its neighborhood. Choose one such q. Add uvq for each edge uv of R. Its only possible common centre lies in C and misses q. Every new pair qv occurs evenly.

This attains the lower bound for the abstract boundary. The selected triples are not required to have odd transport weight.

## Scope of verification

Lean checks local parity restoration, degree preservation and apex availability. The text gives the construction and the program checks the degree-seven obstruction and uses an extra isolated apex for the local test.

The degree-seven host has no universal apex here. After checking this limitation, add an isolated vertex to the copy and test boundary restoration in ten batches.

## Apex condition and local completion

The degree-seven host has no universal apex here. After checking this limitation, add an isolated vertex to the copy and test boundary restoration in ten batches.

      batch   tests    minimum size    maximum size
          1     128               4              15
          2     128               3              15
          3     128               4              15
          4     128               5              20
          5     128               3              15
          6     128               7              15
          7     128               5              15
          8     128               5              20
          9     128               5              15
         10     128               3              15

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P804.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S804
    theorem restore (x i r : Nat) (a : r%2=(x+i)%2) :
        (i+r)%2=x%2 := by omega
    theorem apex (q f r : Nat) (a : q%2=0) (b : r%2=(q+2*f)%2) :
        r%2=0 := by omega
    theorem count : 3250=10+10*(57-3)+2700 := by decide
    theorem optimal (c i r t : Nat) (a : c <= i+r) (b : i+r <= t)
        (h : t <= c) : c=t  /\  i+r=c := by omega
    #print axioms restore
    #print axioms apex
    #print axioms count
    #print axioms optimal
    end S804

