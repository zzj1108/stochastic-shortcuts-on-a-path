# The cubic family at root seven and translation by six

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the weakest rank case at root seven, removing the kernel and the minus-six eigenspace gives a shifted determinant with a quantified factor of two.

## IV   Spectral constraints on even tables

Continue Study 781. Studies 668 and 683 reduce the weakest rank case to edge ratio minus 384 and root seven. Use m locally for multiplicity of seven and k for each root of the irreducible cubic.

    t^4-169t^2+384t+3192=(t-7)(t^3+7t^2-120t-456)

The cubic reduces to t squared times t plus one, while seven consumes no zero root. Removing both families leaves dimension r. Remove all h dimensions at minus six as well and restrict to the rational orthogonal complement U.

    r=3250-m-3k          nullity_2(G on U)=1520-2k-h

## From binary rank to absolute value

On the lattice basis of Study 781 add six times the identity to G. Binary nullity is unchanged and the real determinant is nonzero. Lift binary row reduction by integer swaps and additions. The resulting even rows each supply a factor of two, so

    product_{x on U} abs(x+6) >= 2^(1520-2k-h)

Without removing minus six a zero determinant could not yield a positive bound. Those h terms will be charged separately.

## Scope of verification

Lean checks binary factor budgets and the coefficient relation after translation.

Enumerate small integer matrices of order two and compare the valuation of each nonzero determinant to binary nullity.

## Divisibility tests on small integral matrices

Enumerate small integer matrices of order two and compare the valuation of each nonzero determinant to binary nullity.

      nullity    minimum v2     maximum v2    tested
            0             0              0      6120
            1             1              5      7192
            2             2              5       496

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P782.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S782
    theorem multiply (t : Int) :
        (t-7)*(t*t*t+7*(t*t)-120*t-456)=t*t*t*t-169*(t*t)+384*t+3192 := by
      simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.
        mul_left_comm t 7,Int.mul_left_comm t 120]
      omega
    theorem remaining (k h a : Nat) (p : 2*k+h+a=1520) :
        a=1520-2*k-h  /\  2*k+h <= 1520 := by omega
    #print axioms multiply
    #print axioms remaining
    end S782

