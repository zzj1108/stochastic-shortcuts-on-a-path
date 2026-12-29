# Lossless decomposition and near equality at the new threshold

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

At total 1296 the copy nonedges do not repeat. Together with nonzero corrections they partition the odd tables. Near equality also bounds the exceptions.

## IV   Common covers and directed cuts

In each nonedge table write p for copy multiplicity and delta for the integer correction. By Study 800 their sum plus e is 1540. Put c equal to p plus the indicator of a nonzero correction and h equal to the parity indicator of e. Then c dominates h. Their difference dominates both excess multiplicity above one and the indicator of a nonzero even correction.

Write the total as 1296 plus r with r below 364. Asymmetric directions and the all-even branch are excluded. By Study 832 the total difference is at most r. Write E for repeated incidences. Then

    E <= r       d-m <= r       L+(b-B) <= r

The charges may overlap. At r zero every c equals h. Each odd table is paid by one copy incidence or one odd correction. No two copies share a nonedge.

## Remaining integer freedom

Zero directions would require at least 1858 odd tables, so directions here are nonzero and symmetric. At equality d equals m and is six modulo 30. Study 798 gives an even odd-weight count F with three times F at least m.

## Scope of verification

Lean checks table costs, bounds for three kinds of excess and the equality parameters.

Record only candidates compatible with divisibility and totals. Table realization remains open.

## Arithmetic candidates at equality

Record only candidates compatible with divisibility and totals. Table realization remains open.

       P      d=m      B       minimum F
       0     1296    1296             432
       1     1266    1296             422
       2     1236    1296             412
       3     1206    1296             402
       4     1176    1296             392
       5     1146    1296             382
       6     1116    1296             372
       7     1086    1296             362
       8     1056    1296             352
       9     1026    1296             342
      10      996    1296             332
      11      966    1296             322
      12      936    1296             312
      13      906    1296             302
      14      876    1296             292
      15      846    1296             282
      16      816    1296             272
      17      786    1296             262
      18      756    1296             252
      19      726    1296             242
      20      696    1296             232
      21      666    1296             222
      22      636    1296             212
      23      606    1296             202
      24      576    1296             192
      25      546    1296             182
      26      516    1296             172
      27      486    1296             162
      28      456    1296             152
      29      426    1296             142
      30      396    1296             132
      31      366    1296             122
      32      336    1296             112
      33      306    1296             102
      34      276    1296              92
      35      246    1296              82
      36      216    1296              72
      37      186    1296              62
      38      156    1296              52
      39      126    1296              42
      40       96    1296              32
      41       66    1296              22
      42       36    1296              12
      43        6    1296               2

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P833.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S833
    theorem localCost (p h c i : Nat) (x : h <= 1) (y : c=p+i) :
        p <= c+1-h := by omega
    theorem stability (B r P d m E b L : Nat)
        (a : 1296 <= B) (c : 30*P+d=1296+r) (u : E+B <= 30*P+d)
        (v : B <= 30*P+m) (w : m <= d) (x : B <= b) (y : b+L=30*P+d) :
        E <= r  /\  d-m <= r  /\  L+(b-B) <= r  /\ 
        (r=0  ->  B=1296  /\  d=m  /\  d%30=6  /\  P <= 43) := by omega
    #print axioms localCost
    #print axioms stability
    end S833

