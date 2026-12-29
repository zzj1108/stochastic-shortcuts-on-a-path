# Quartic factorizations and real roots allowed by edge ratios

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Edge ratios of a symmetric signing leave eight reducible quartics up to overall sign reversal. Four allow only one integer root to contribute to nullity. The other four require simultaneous control of an integer root and a cubic conjugate family.

## 1   Why an edge ratio is a small even integer

Use the symmetric branch of Study 667. On a host edge xy the identity and G squared have zero entries, so Q(xy) divided by G(xy) sums the signs of pentagons through this edge. A length-four connecting walk cannot backtrack since this would give a two-step path between neighbors.

Choose one other neighbor at each end. They are distinct and nonadjacent and a unique intermediate point closes the pentagon. There are 56 squared terms. For any such ratio h,

    -3136 <= h <= 3136       h even       p_h(t)=t^4-169t^2-h t+3192

## 2   Excluding quadratic pairings

By Gauss's lemma a reducible monic integral polynomial admits monic integral factors. For two quadratics the vanishing cubic coefficient gives

    (t^2+a t+b)(t^2-a t+c)      bc=3192      a^2=169+b+c
    h=a(b-c)

Take b with smaller absolute value, at most 56. Enumerate positive divisors of 3192 through 56 with both choices of common sign. The sole square target occurs at 8 and 399 with square root 24 and required absolute ratio 9384, outside the interval.

## 3   Linear factors and cubic discriminants

Reducibility now requires an integer root. Simultaneous negation of t and h permits a positive root r. Above 57 the expression below exceeds the ratio range. An integer root divides 3192.

    h=r^3-169r+3192/r
    p_h(t)/(t-r)=t^3+r t^2+(r^2-169)t-3192/r

The surviving r are 1, 2, 3, 4, 6, 7, 12 and 14. Eight divides the constant but gives the odd ratio negative 441. The cubic quotient is irreducible, since a further linear factor would allow regrouping into the forbidden quadratic pair.

At 1, 2, 3 and 14 the cubic discriminant is negative and the family includes nonreal roots. None of this irreducible family can occur in the spectrum of a real symmetric matrix. At 4, 6, 7 and 12 the discriminant is positive and all three real roots must have equal multiplicity in an integral characteristic polynomial.

## 4   Finite checks

Lean checks divisor range, root filtering, discriminant signs and quadratic pairings. The program verifies coefficient identities and lists all candidates. Gauss's lemma and real symmetry enter in the text. This classification of necessary conditions asserts no global realization.

## Integer roots and cubic factors

Stars denote admissible ratios. Only positive roots are shown.

        r        h      c      d             disc
    *   1     3024   -168  -3192       -246439200
    *   2     1266   -165  -1596        -41166120
    *   3      584   -160  -1064         -4644320
    *   4      186   -153   -798          6502200
    *   6     -266   -133   -532         10507000
    *   7     -384   -120   -456          9523680
        8     -441   -105   -399          7887705
    *  12      -34    -25   -266          1517080
    *  14      606     27   -228          -388200
       19     3816    192   -168        -22188000
       21     5864    272   -152        -58488800
       24     9901    407   -133       -190770575
       28    17334    615   -114       -659581320
       38    48534   1275    -84      -5998294920
       42    67066   1595    -76     -11812494920
       56   166209   2967    -57     -76999092375
       57   175616   3080    -56     -86186700320

## Quadratic pairings

Use zero for a negative target. The last column reports absolute ratios for squares only.

       b      c   target   trial   error   ratio
       1   3192     3362      57    -113       -
      -1  -3192    -3024       0    3024       -
       2   1596     1767      42      -3       -
      -2  -1596    -1429       0    1429       -
       3   1064     1236      35     -11       -
      -3  -1064     -898       0     898       -
       4    798      971      31     -10       -
      -4   -798     -633       0     633       -
       6    532      707      26     -31       -
      -6   -532     -369       0     369       -
       7    456      632      25      -7       -
      -7   -456     -294       0     294       -
       8    399      576      24       0    9384
      -8   -399     -238       0     238       -
      12    266      447      21      -6       -
     -12   -266     -109       0     109       -
      14    228      411      20     -11       -
     -14   -228      -73       0      73       -
      19    168      356      18     -32       -
     -19   -168      -18       0      18       -
      21    152      342      18     -18       -
     -21   -152       -4       0       4       -
      24    133      326      18      -2       -
     -24   -133       12       3      -3       -
      28    114      311      17     -22       -
     -28   -114       27       5      -2       -
      38     84      291      17      -2       -
     -38    -84       47       6     -11       -
      42     76      287      16     -31       -
     -42    -76       51       7      -2       -
      56     57      282      16     -26       -
     -56    -57       56       7      -7       -

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P668.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S668
    def H (r : Int) := r^3 - 169*r + 3192/r
    def disc (r : Int) :=
      let c := r*r-169
      let d := -(3192/r)
      r*r*c*c - 4*c^3 - 4*r^3*d - 27*d*d + 18*r*c*d
    def small (r : Nat) := [1,2,3,4,6,7,12,14].contains r
    theorem roots : forall  j : Fin 57,
        let r := j.val+1
        (3192%r=0  /\  (H r).natAbs <= 3136  /\  H r % 2 = 0)  iff  small r=true :=
         by
      decide +kernel
    theorem types : forall  j : Fin 57,
        let r := j.val+1
        small r=true  ->  (disc r < 0  iff  [1,2,3,14].contains r=true) := by
      decide +kernel
    def check (b : Nat) : Bool :=
      let c := 3192/b
      decide (3192%b != 0  \/  forall  i : Fin 60,
         (i.val*i.val != 169+b+c  \/  3136 < i.val*(c-b))  /\  i.val*i.val+b+c != 
        169)
    theorem trialLimit (a : Nat) (h : a*a <= 169+56+3192) : a < 60 := by
      apply Nat.lt_of_not_ge
      intro h'
      have t := Nat.mul_le_mul h' h'
      omega
    theorem noPairs : forall  i : Fin 56, check (i.val+1) = true := by decide 
        +kernel
    theorem divisorBound (a b : Nat) (h : a*b=3192) (ord : a <= b) :
        a <= 56 := by
      have u := Nat.mul_le_mul_left a ord
      apply Nat.le_of_not_gt
      intro h'
      have p : 57 <= a := by omega
      have t := Nat.mul_le_mul p p
      omega
    theorem signs (p n : Int) (t : p+n=3136) (h : 0 <= p) (k : 0 <= n) :
        -3136 <= p-n  /\  p-n <= 3136  /\  (p-n)%2=0 := by omega
    #print axioms roots
    #print axioms types
    #print axioms trialLimit
    #print axioms noPairs
    #print axioms divisorBound
    #print axioms signs
    end S668

