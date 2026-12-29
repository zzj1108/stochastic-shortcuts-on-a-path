# Compressing a heavy cover and removing redundancy

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With a positive count of at most 870 odd tables, vertices of degree at least 30 contain a cover of size at most 29. Compression does not assume that every heavy vertex initially has an outside neighbour.

## II   Adaptive covers of odd tables

Study 716 gives a heavy cover of size at most twice 870 divided by 30, namely 58. At 58 all degrees are spent, leaving the other vertices isolated, so any one cover vertex can be dropped. Continue until minimal, obtaining W of size w at most 57.

Each member has at least 58 minus w outside neighbours by Study 702. Counting each crossing once on the outside gives

    1740 >= 2B >= 30w+w(58-w)

From 31 through 57 the minimum of the final sum is 1767. At 30 both sides are tight, all crossing degrees equal 28 and all total degrees equal 30. Thus every cover vertex has two internal incidences.

Yet each crossing degree at the floor makes every kernel word one on W. Recovery in Study 702 removes every internal edge. Thus only covers through 29 vertices remain.

## Scope of verification

Lean checks the concave quadratic, boundary degrees and the empty-interior contradiction.

Compare degree floors on the two sides with the available 1740.

## Total degrees for a minimal heavy cover

Compare degree floors on the two sides with the available 1740.

     w     inside   outside   total    excess
    30        900       840    1740         0
    31        930       837    1767        27
    32        960       832    1792        52
    33        990       825    1815        75
    34       1020       816    1836        96
    35       1050       805    1855       115
    36       1080       792    1872       132
    37       1110       777    1887       147
    38       1140       760    1900       160
    39       1170       741    1911       171
    40       1200       720    1920       180
    41       1230       697    1927       187
    42       1260       672    1932       192
    43       1290       645    1935       195
    44       1320       616    1936       196
    45       1350       585    1935       195
    46       1380       552    1932       192
    47       1410       517    1927       187
    48       1440       480    1920       180
    49       1470       441    1911       171
    50       1500       400    1900       160
    51       1530       357    1887       147
    52       1560       312    1872       132
    53       1590       265    1855       115
    54       1620       216    1836        96
    55       1650       165    1815        75
    56       1680       112    1792        52
    57       1710        57    1767        27

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P717.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S717
    theorem middle : forall  w : Fin 58, 31 <= w.val  -> 
        1767 <= 30*w.val+w.val*(58-w.val) := by decide +kernel
    theorem compress (w c e : Nat) (a : w <= 57)
        (b : c+e <= 870) (r : 30*w <= c+2*e)
        (d : w*(58-w) <= c) (f : c=w*(58-w)  ->  e=0) :
        w <= 29 := by
      by_cases u : 31 <= w
      * have t : 1767 <= 30*w+w*(58-w) := middle <w,by omega> u
        omega
      by_cases v : w=30
      * subst w; omega
      * omega
    #print axioms middle
    #print axioms compress
    end S717

