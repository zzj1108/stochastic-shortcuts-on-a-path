# Piecewise constraints on unsaturated low directions

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

At doubled odd count at most 2412 a vertex below truncation with direction degree at most ten has at least twelve zero-row neighbours. Degrees twelve and fourteen have separate floors.

## I   Transport parity and local cancellation

Suppose k is at most d plus 54 with R at most 2412. Substitute the lower bound d for k on the left side of Study 757 to get

    894+3dz <= 56d+58z

For d at most ten and z at most eleven, the right side less three times dz is largest at eleven and at most 868, impossible. For twelve and fourteen direct calculation gives at least eleven and seven respectively.

## Pricing and scope

If such a low vertex has a direction neighbour, each associated angle group requires at least thirteen partners by Study 759. The charge falls on the neighbour at that centre. It does not force the low vertex itself to have odd degree thirteen.

At sixteen the inequality permits zero z. Higher degrees will require the host common-neighbour constraint.

## Scope of verification

Lean checks the necessary conditions for all even direction degrees and zero counts, including rounding.

Enumerate the actual odd degrees for every direction degree without substituting the latter.

## Scanning directional prices

Enumerate the actual odd degrees for every direction degree without substituting the latter.

       d   min z   odd fee   max k when z minimal
       0      16        17                   2
       2      16        17                   4
       4      15        15                   4
       6      14        15                   6
       8      14        15                  10
      10      12        13                  10
      12      11        11                  12
      14       7         7                  14
      16       0         1                  18
      18       0         1                  72
      20       0         1                  74
      22       0         1                  76
      24       0         1                  78
      26       0         1                  80
      28       0         1                  82
      30       0         1                  84
      32       0         1                  86
      34       0         1                  88
      36       0         1                  90
      38       0         1                  92
      40       0         1                  94
      42       0         1                  96
      44       0         1                  98
      46       0         1                 100
      48       0         1                 102
      50       0         1                 104
      52       0         1                 106
      54       0         1                 108
      56       0         1                 110

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P760.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S760
    def test (i j : Nat) : Bool :=
      let d := 2*i
      decide (894+3*d*j <= 56*d+58*j  -> 
        (d <= 10  ->  12 <= j)  /\  (d=12  ->  11 <= j)  /\  (d=14  ->  7 <= j))
    theorem grid : forall  i : Fin 29, forall  j : Fin 58, test i.val j.val=true :=
         by decide +kernel
    theorem oddCharge (n z : Nat) (a : 12 <= z) (b : z <= n) (c : n%2=1) :
        13 <= n := by omega
    #print axioms grid
    #print axioms oddCharge
    end S760

