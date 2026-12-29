# Heavy incidences returning to a pentagon

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

The pentagon case still forces P plus m at least 143. The extra charge comes from exterior heavy columns unable to fit all partners among themselves.

## V   Copy bounds and zero-copy tests

Take the pentagon W from Study 844 and let l and h count exterior lights and heavies. Study 843 gives at least 50 exterior heavies. None can partner a light or it would belong to W. Of at least 54 partners at most h less one fit outside. Write j for H edges from exterior heavies to W.

    h >= 50       h+l >= 270       j+h^2 >= 55h

Let T count actual copy incidences on W. Reserve up to nine units per exterior correction endpoint and charge the rest directly. A real cycle incidence supplies at most six H partners. The two l and j terms pay distinct edges. Odd corrections supply at most twice m endpoint incidences.

    4l+9h+T <= 10P+9m        2l+j <= 6T+2m
    60(P+m) >= 26l+54h+j >= 7020+28h+j

At h at least 55 the last expression reaches 8560. From 50 through 54 substitution gives at least the same, exceeding 142 times 60. The additional term beyond light contacts is essential in the lower range.

## Scope of verification

Lean combines exterior reservations, cycle costs and internal heavy capacity.

Fix the minimum of 270 exterior points and compare heavy counts.

## Heavy counts and forced returns

Fix the minimum of 270 exterior points and compare heavy counts.

       heavy    light    return   60N floor
          50      220       250        8670
          51      219       204        8652
          52      218       156        8632
          53      217       106        8610
          54      216        54        8586
          55      215         0        8560
          56      214         0        8588
          57      213         0        8616
          58      212         0        8644
          59      211         0        8672
          60      210         0        8700
          61      209         0        8728
          62      208         0        8756
          63      207         0        8784
          64      206         0        8812
          65      205         0        8840

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P845.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S845
    theorem returns (l h j T P m : Nat) (a : 50 <= h) (b : 270 <= l+h)
        (c : 55*h <= j+h*h) (d : 4*l+9*h+T <= 10*P+9*m)
        (e : 2*l+j <= 6*T+2*m) : 143 <= P+m := by
      by_cases q : 55 <= h
      * omega
      * have u := Nat.mul_le_mul_right (h-50) (show h <= 55 by omega)
        rw [Nat.mul_sub,Nat.mul_sub] at u
        have v := Nat.mul_le_mul_left h a
        have y := Nat.mul_le_mul_left 55 a
        omega
    #print axioms returns
    end S845

