# A twenty-level integer certificate for maximum-degree deletion

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For an odd-table graph with at most 720 edges, successive maximum-degree deletion leads to two possibilities. Either all edges are covered within nineteen steps, or at most 256 remain and maximum degree is at least 25. A layerwise certificate allows any choices among tied vertices.

## 1   Why deletion order may adapt

By Study 675 after any w deletions the remaining odd-table graph satisfies binary constraints at distance parameter g equal to 58 minus w. At each step rows and columns are selected afresh from original adjacency. No earlier kernel vector must survive. Omitted isolates are not counted as operations.

Suppose the current edge count is at most t and the proposed degree floor is k. If maximum degree is below k, take l to be maximum degree for short support. For long support let d be minimum positive degree and l the lightest neighbor degree there. The two failure certificates would be

    0 <= l < k       2l >= g       l(g-l) <= t
    1 <= d <= l < k      d(ceil(3g/2)-d+l) <= 2t      (g-d)(g-l)+l <= 2t

Every tested k is below g so positive parts create no ambiguity. Negating both finite existence statements row by row confirms loss of at least k edges without knowing the exact edge count.

## 2   Recursion by layers

Start with t equal to 720. If nonempty delete a maximum-degree vertex and take t minus k as the new ceiling. The first nineteen floors are as follows, with twelve final entries equal to 24.

    26 26 25 25 25 24 25 24 24 24 24 24 24 24 24 24 24 24 24

For example the first step gives at least 40 on short support and 26 on long support, so use 26. Step six allows 24 and step seven guarantees 25. Actual maximum degree cannot increase. Only the strength of the two separate lower bounds changes.

## 3   The terminal layer

If edges remain after nineteen steps, every deletion occurred and removed at least 464 edges altogether. Thus t is at most 256. Testing g equal to 39 gives maximum degree at least 25. This applies to every earlier choice and feeds back into earlier steps.

We retain the nonempty terminal hypothesis so the final test is not mistaken for another actual deletion. The selected vertices constitute a cover only after the nonempty case has been excluded.

## 4   Checks

Lean derives both degree floors from finite negations, performs kernel reduction on twenty parameter sets and checks cumulative loss. The program searches in the opposite direction for the smallest still admissible numerical candidates and tabulates both costs.

## Layerwise maximum degree certificates

Minimize separately in both support ranges. At row 19 only the pre-deletion floor is needed.

      w    g    cap  short   long     d  floor   next
      0   58    720     40     26    14     26    694
      1   57    694     40     26    14     26    668
      2   56    668     39     25    14     25    643
      3   55    643     39     25    13     25    618
      4   54    618     38     25    13     25    593
      5   53    593     37     24    13     24    569
      6   52    569     37     25    11     25    544
      7   51    544     36     24    12     24    520
      8   50    520     36     24    11     24    496
      9   49    496     35     24    11     24    472
     10   48    472     35     24    10     24    448
     11   47    448     34     24    10     24    424
     12   46    424     34     24     9     24    400
     13   45    400     33     24     9     24    376
     14   44    376     33     24     8     24    352
     15   43    352     32     24     8     24    328
     16   42    328     32     24     7     24    304
     17   41    304     32     24     7     24    280
     18   40    280     31     24     7     24    256
     19   39    256     31     25     5     25    231

## Extremal long support candidates

Numerical witnesses attain the least neighbor degree in the two scalar constraints alone.

      w    d    l     mass   product    2cap
      0   14   26     1386      1434    1440
      1   14   26     1372      1359    1388
      2   14   25     1330      1327    1336
      3   13   25     1235      1285    1286
      4   13   25     1209      1214    1236
      5   13   24     1183      1184    1186
      6   11   25     1012      1132    1138
      7   12   24     1068      1077    1088
      8   11   24      968      1038    1040
      9   11   24      957       974     992
     10   10   24      860       936     944
     11   10   24      850       875     896
     12    9   24      756       838     848
     13    9   24      747       780     800
     14    8   24      656       744     752
     15    8   24      648       689     704
     16    7   24      560       654     656
     17    7   24      553       602     608
     18    7   24      539       552     560
     19    5   25      395       501     512

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P676.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S676
    def row (g t k : Nat) : Bool := decide (forall  i : Fin k,
      let l := i.val
      (2*l < g  \/  t < l*(g-l))  /\ 
      forall  j : Fin k, let d := j.val+1
        l < d  \/  2*t < d*((3*g+1)/2-d+l)  \/  2*t < (g-d)*(g-l)+l)
    theorem floorShort (g t k L : Nat) (h : row g t k = true)
        (a : g <= 2*L) (b : L*(g-L) <= t) : k <= L := by
      apply Nat.le_of_not_gt
      intro u
      unfold row at h
      have w := (of_decide_eq_true h <L,u>).1
      change 2*L < g  \/  t < L*(g-L) at w
      omega
    theorem floorLong (g t k d l L : Nat) (h : row g t k = true)
        (a : 0 < d) (b : d <= l) (c : l <= L)
        (e : d*((3*g+1)/2-d+l) <= 2*t)
        (f : (g-d)*(g-l)+l <= 2*t) : k <= L := by
      apply Nat.le_of_not_gt
      intro u
      unfold row at h
      have w := (of_decide_eq_true h <l,by omega>).2 <d-1,by omega>
      change l < d-1+1  \/  2*t < (d-1+1)*((3*g+1)/2-(d-1+1)+l)  \/ 
        2*t < (g-(d-1+1))*(g-l)+l at w
      rw [Nat.sub_add_cancel a] at w
      omega
    theorem step0 : row 58 720 26 = true := by decide +kernel
    theorem step1 : row 57 694 26 = true := by decide +kernel
    theorem step2 : row 56 668 25 = true := by decide +kernel
    theorem step3 : row 55 643 25 = true := by decide +kernel
    theorem step4 : row 54 618 25 = true := by decide +kernel
    theorem step5 : row 53 593 24 = true := by decide +kernel
    theorem step6 : row 52 569 25 = true := by decide +kernel
    theorem step7 : row 51 544 24 = true := by decide +kernel
    theorem step8 : row 50 520 24 = true := by decide +kernel
    theorem step9 : row 49 496 24 = true := by decide +kernel
    theorem step10 : row 48 472 24 = true := by decide +kernel
    theorem step11 : row 47 448 24 = true := by decide +kernel
    theorem step12 : row 46 424 24 = true := by decide +kernel
    theorem step13 : row 45 400 24 = true := by decide +kernel
    theorem step14 : row 44 376 24 = true := by decide +kernel
    theorem step15 : row 43 352 24 = true := by decide +kernel
    theorem step16 : row 42 328 24 = true := by decide +kernel
    theorem step17 : row 41 304 24 = true := by decide +kernel
    theorem step18 : row 40 280 24 = true := by decide +kernel
    theorem step19 : row 39 256 25 = true := by decide +kernel
    theorem budget (t u a : Nat) (h : t <= 720) (s : 464 <= a)
        (r : u+a = t) : u <= 256 := by omega
    theorem losses : 
        (26+26+25+25+25+24+25+24+24+24+24+24+24+24+24+24+24+24+24:Nat)=464 := by 
        decide
    #print axioms floorShort
    #print axioms floorLong
    #print axioms step0
    #print axioms step1
    #print axioms step2
    #print axioms step3
    #print axioms step4
    #print axioms step5
    #print axioms step6
    #print axioms step7
    #print axioms step8
    #print axioms step9
    #print axioms step10
    #print axioms step11
    #print axioms step12
    #print axioms step13
    #print axioms step14
    #print axioms step15
    #print axioms step16
    #print axioms step17
    #print axioms step18
    #print axioms step19
    #print axioms budget
    #print axioms losses
    end S676

