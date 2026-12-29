# Three layers around a minimum fixed support

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

A fixed vector of weight 58 determines layers of sizes 58, 1624 and 1568. The second is indexed by unmatched pairs of the first, and each third-layer point reads out a perfect matching.

## III   Global bounds and odd corrections

Let X be a size-58 side from Study 772. The nonnegative moments sum to zero, so X induces a perfect matching. Exterior vertices see two or zero X points and are placed in Y or Z respectively.

Each unmatched pair of X has a unique centre outside X since internal degrees are one. Thus these unordered pairs index Y, with elements written y(ij).

    |Y|=58*56/2=1624          |Z|=3250-58-1624=1568

## Readings by layer

Applying A squared to the indicator of X gives 56 at each Y point. Its two X neighbours contribute one each and 27 Y neighbours supply the rest. There are 28 neighbours in Z. At a Z point the result is 58, giving 29 neighbours in Y.

Each z in Z and i in X have a unique common neighbour in Y. Hence the 29 labels cover X without duplication or omission.

## Scope of verification

Lean verifies sizes and neighbour counts for all three layers.

Test analogous counts for odd degrees and check interlayer handshakes without assuming graph existence.

## Integral layer checks

Test analogous counts for odd degrees and check interlayer handshakes without assuming graph existence.

     degree     X       Y       Z     Y to Z     Z to Y
          3     4       4       2          1          2
          5     6      12       8          2          3
          7     8      24      18          3          4
          9    10      40      32          4          5
         11    12      60      50          5          6
         13    14      84      72          6          7
         15    16     112      98          7          8
         17    18     144     128          8          9
         19    20     180     162          9         10
         21    22     220     200         10         11
         23    24     264     242         11         12
         57    58    1624    1568         28         29

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P773.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S773
    theorem layers (Y Z a b c d : Nat) (x : 2*Y=58*56)
        (n : 58+Y+Z=3250) (p : 2+2*a=56) (q : a+b+2=57)
        (r : 2*c=58) (s : c+d=57) :
        Y=1624  /\  Z=1568  /\  a=27  /\  b=28  /\  c=29  /\  d=28 := by omega
    #print axioms layers
    end S773

