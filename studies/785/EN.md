# Controlling logarithmic loss near minus six

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

A pointwise lower bound for residual eigenvalues explicitly handles shifted distances below one using a logarithmic tangent and a negative discriminant.

## IV   Spectral constraints on even tables

Write y for x plus six, v for its absolute value and u for the polynomial of Study 783. For positive v at most one the target is the following with natural logarithms.

    u=6y^2-183y+79        u^2 >= 2800+4374 log v

Integrating two divided by one less the square from zero to one third gives log two. The first two terms of the positive series yield the lower bound 56 over 81. At v at most one half the right side is already negative.

## Tangent at one half

On the remaining interval log v is at most twice v less one and log two. It suffices to dominate 8748v minus 4598. For positive y, minus u reaches 177v less 79 since six times v squared is at most six times v. For negative y, u is larger. The minorant is positive throughout.

    (177v-79)^2-8748v+4598 = 31329v^2-36714v+10839

The leading term is positive and the discriminant is minus 10382328, proving strict positivity with room to spare.

## Scope of verification

Lean checks the integer discriminant and rational constants. Real logarithms and the continuous interval argument are in the text.

Vary the slope of the affine minorant with other parameters fixed and report four times the outer product less the linear coefficient squared.

## Stability of the discriminant

Vary the slope of the affine minorant with other parameters fixed and report four times the outer product less the linear coefficient squared.

       slope     positive margin     certified
         170           -14941264         False
         171           -11433960         False
         172            -7889872         False
         173            -4309000         False
         174             -691344         False
         175             2963096          True
         176             6654320          True
         177            10382328          True
         178            14147120          True
         179            17948696          True
         180            21787056          True
         181            25662200          True
         182            29574128          True
         183            33522840          True

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P785.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S785
    theorem margin : 4*31329*10839=36714*36714+10382328  /\ 
        4374*56=3024*81  /\  4374+3024=2800+4598  /\ 
        177*177=31329  /\  2*177*79+8748=36714  /\ 
        79*79+4598=10839 := by decide
    theorem clear (x y : Int)
        (a : 0 <= (62658*x-36714*y)*(62658*x-36714*y))
        (b : 0 <= y*y) :
        0 <= 31329*(x*x)-36714*(x*y)+10839*(y*y) := by
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm x 62658,
        Int.mul_left_comm y 62658,Int.mul_left_comm x 36714,Int.mul_left_comm y 
        36714,
        Int.mul_comm y x] at a
      omega
    #print axioms margin
    #print axioms clear
    end S785

