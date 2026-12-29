# Charging both ends of a light exterior incidence

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Let W contain active vertices of internal degree at least 58 minus a. Suppose odd degrees above a outside W reach K. For nonempty zero-direction support below 2460 tables, twice B is at least K times the gap from w to 58 plus four times the excess of u over 58, for K at least four and w at most 58.

## III   Supports and weights with zero directions

Take threshold a in Study 722. Outside W write l for light and h for heavy counts. Then w plus h reaches 58. Every H neighbour of a light point belongs to W because k(x) plus q(y) reaches 58. Light degrees sum to at least twice l and degrees in W also sum to at least twice l.

The first two charges use opposite ends of the same edges, valid in a degree sum. The third group is disjoint from both.

    2B >= Kh+4l = 4(u-w)+(K-4)h
    2B >= K(58-w)+4(u-58)

When K exceeds four, equality requires exactly 58 minus w exterior heavy columns, degree two on every light point and all W degrees spent on light points. Each odd edge internal to W therefore adds at least two to the cost.

## Scope of verification

Lean verifies aggregation on three disjoint sets.

For three support sizes enumerate all admissible heavy counts.

## Monotonicity in exterior heavy count

For three support sizes enumerate all admissible heavy counts.

        u    w    K   heavy   minimum total
      260    5   56      53            3776
      260    5   56      54            3828
      260    5   56      55            3880
      260    5   56      56            3932
      260    5   56      57            3984
      271    5   54      53            3714
      271    5   54      54            3764
      271    5   54      55            3814
      271    5   54      56            3864
      271    5   54      57            3914
      739   27   42      31            4026
      739   27   42      32            4064
      739   27   42      33            4102
      739   27   42      34            4140
      739   27   42      35            4178

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P727.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S727
    theorem price (w h l K B u : Nat) (n : w+h+l=u) (s : w <= 58)
        (r : 58 <= w+h) (k : 4 <= K) (b : K*h+4*l <= 2*B) :
        K*(58-w)+4*(u-58) <= 2*B := by
      have a := Nat.mul_le_mul_left (K-4) (show 58-w <= h by omega)
      have q := Nat.mul_le_mul_right h k
      rw [Nat.sub_mul,Nat.sub_mul] at a
      omega
    #print axioms price
    end S727

