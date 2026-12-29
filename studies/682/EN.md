# The binary commutant after dividing the residual by four

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

The original odd-table matrix vanishes in the even branch. Extracting one further bit of the integral residual shows that nonedges with even-transport count two modulo four form an even-degree graph. The accompanying edge labels are determined up to global complementation.

## 1   Integral division precedes reduction

Let A be adjacency of a hypothetical degree 57 Moore graph and G the signing of Study 638. The Q of Study 681 equals twice the deviation times a matching sign on nonedges, is divisible by four on edges and has zero diagonal. We can define

    K=(Q/4) mod 2        K=U+L        AK=KA

Here U is the nonedge part and L the host edge part. Divide the integer commutation identity by four before reduction. Both orientations of G reduce to A. Entries of U are the parity of half the difference between e and 1540, hence mark exactly e congruent to two modulo four.

## 2   Diagonal cancellation determines remote row sums

Over the binary field A squared equals A plus the all-ones matrix J. Hence K commutes with J and every row has one common sum r. Symmetry and zero diagonal give an alternating bilinear form, so AKA has vanishing diagonal.

    AKA=K A^2=KA+KJ

The diagonal of KA at x is the row sum of L there and the corresponding entry of KJ is r. Thus each row of L sums to r and every row of U sums to zero. In particular a nonempty U contains a cycle. Its edges are host nonedges so a length restriction of five does not follow.

## 3   Determining edge labels from nonedges

Compare the commutation identity at the ends of a two-step path x,y,z. The unique common neighbor leaves one L term on each side.

    L(x,y)+L(y,z)=(AU+UA)(x,z)

This supplies label differences between incident edges. Fix one initial label and propagate on a spanning tree of the line graph. Nontree edges must still agree, and AU must equal UA on host edges. Conversely these two checks and the automatic diagonal suffice for full commutation.

When U vanishes, L is zero or A. Thus all edge ratios in either signing convention agree modulo eight with residue zero or four. Specifying r resolves the choice since host degree is odd.

## 4   Checks and limits

Lean checks paired cancellation, row sums, angular transfer and integral lifting. The program eliminates commutation equations in all 45 unordered positions of the cubic example and verifies the row conditions pointwise. These tests impose necessary conditions without interpreting arbitrary commuting matrices as transports.

## Linear tests on the cubic commutant

Remainders test the remote row sum and the edge row sum relative to vertex zero.

       v   rank    null   remote     edge
       0     28      17        0        0
       1     28      17        0        0
       2     28      17        0        0
       3     28      17        0        0
       4     28      17        0        0
       5     28      17        0        0
       6     28      17        0        0
       7     28      17        0        0
       8     28      17        0        0
       9     28      17        0        0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P682.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S682
    def sum (xs : List Bool) := xs.foldr (fun x y => x ^^ y) false
    theorem double (xs : List Bool) :
        sum (xs ++ xs) = false := by
      have dist : forall  a b : List Bool, sum (a++b) = (sum a ^^ sum b) := by
        intro a b
        induction a with
        | nil => simp [sum]
        | cons x t ih =>
          change (x ^^ sum (t++b)) = (x ^^ sum t ^^ sum b)
          rw [ih,Bool.xor_assoc]
      rw [dist]
      simp
    theorem row (r s t : Bool) (decomp : (s ^^ t) = r)
        (diag : (t ^^ r)=false) : s=false  /\  t=r := by
      cases r <;> cases s <;> cases t <;> simp_all
    theorem transfer (a b c d : Bool) (h : (a ^^ b)=(c ^^ d)) :
        (a ^^ c)=(b ^^ d) := by
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all
    theorem lift (m n h : Int) (a : m%2=n%2)
        (b : h=4*m) : (h-4*n)%8=0 := by omega
    #print axioms double
    #print axioms row
    #print axioms transfer
    #print axioms lift
    end S682

