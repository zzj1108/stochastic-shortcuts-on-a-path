# Recovering a directed matrix on a cover from private neighbors

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Suppose the odd-table graph and direction graph have a common vertex cover of size at most 57. Over the binary field we recover a unique directed square matrix from an exterior identity. Its symmetrization is the inner direction graph. The formula represents every exterior row by an exclusive sum of distinguished rows.

## 1   Matrix dimensions

Let A be host adjacency, H the odd-table matrix and D the direction matrix. Assume D is symmetric and the identity of Study 655 holds. Let W be a common cover and L its complement. We index blocks in the order W,L.

    B=A[L,W]      K=I+A[L,L]      T=H[L,W]      E=D[L,W]      J=D[W,W]

Both L principal blocks vanish by the cover condition. Matrices B,T,E have identical rectangular dimensions. Define the corrected cross block X by

    X = T + K E

## 2   Exterior compression

The L principal block of H plus AH plus HA is B times the transpose of T plus its transpose. On the right retain all paths through W in the two multiplications by I plus A.

    B T^t + T B^t = B J B^t + B E^t K + K E B^t
    B X^t + X B^t = B J B^t

Here K is symmetric. Covering only H would leave an additional product of K, the exterior block of D and K. The common cover of Study 662 removes precisely this term.

## 3   Existence of private neighbors

A private neighbor of i is a vertex in L adjacent to i alone among W. Another member of W removes at most one candidate of i, either itself if adjacent or the unique common neighbor otherwise. Thus each i has at least 58 minus w choices for cover size w.

Select one p(i) for each i. Its row of B is the corresponding unit row. Take these rows of X as a square matrix S. No additional global ordering is needed beyond a consistent choice of coordinates.

## 4   Recovery, uniqueness and converse

Substituting two private rows into the equation of Section 2, then an arbitrary row y and one private row, gives

    S(i,j)+S(j,i) = J(i,j)
    X(y,j) + sum_{k in N(y) cap W} S(j,k) = sum_{k in N(y) cap W} J(k,j)

Substitute the first identity. Repeated terms cancel and X equals BS. Any other private choices return the same S because every private row reads the same distinguished row. Conversely, substitution of BS solves the exterior equation whenever S plus its transpose equals J.

For fixed alternating J each diagonal of S and one bit per unordered distinct pair are free. Thus the exterior equation alone has two raised to w times its successor divided by two solutions. Host edge support and the direction definition still constrain these choices.

## 5   A checkable private-row proof

Lean represents rows of B by index lists and proves distributivity of exclusive sums. It derives both recovery assertions directly from the arbitrary-row and private-row equations for lists of arbitrary finite length. The graph supplies the private neighbors and block identity in the text.

The program enumerates every X in models with one to three columns, checks the original equation and counts fibers above J. An all-one row tests simultaneous cancellation of several distinguished rows.

## Full binary block test

Append all-one and zero rows to the identity and test all candidates.

      w    wtX   wtD/2   count
      1      0      0       1
      1      2      0       1
      2      0      0       1
      2      2      0       2
      2      2      1       4
      2      4      0       5
      2      4      1       4
      3      0      0       1
      3      2      0       3
      3      2      1      12
      3      2      2       3
      3      4      0      15
      3      4      1      36
      3      4      2      48
      3      4      3      12
      3      6      0      26
      3      6      1      96
      3      6      2      90
      3      6      3      40
      3      8      0      15
      3      8      1      36
      3      8      2      48
      3      8      3      12
      3     10      0       3
      3     10      1      12
      3     10      2       3
      3     12      0       1

## Degrees of freedom and private rows

The middle columns give alternating dimension and fiber dimension.

      w    w^2      alt    fiber   private
      1      1        0        1        57
      2      4        1        3        56
      3      9        3        6        55
      4     16        6       10        54
      5     25       10       15        53
      6     36       15       21        52
      7     49       21       28        51
      8     64       28       36        50
      9     81       36       45        49
     10    100       45       55        48
     11    121       55       66        47
     12    144       66       78        46
     13    169       78       91        45
     14    196       91      105        44
     15    225      105      120        43
     16    256      120      136        42
     17    289      136      153        41
     18    324      153      171        40
     19    361      171      190        39

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P663.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S663
    def bitSum {I : Type} (is : List I) (f : I  ->  Bool) : Bool :=
      match is with
      | [] => false
      | i::t => f i ^^ bitSum t f
     
    theorem linear {I : Type} (is : List I) (f g : I  ->  Bool) :
        bitSum is (fun i => f i ^^ g i) = (bitSum is f ^^ bitSum is g) := by
      induction is with
      | nil => rfl
      | cons i t ih =>
        simp only [bitSum,ih]
        cases f i <;> cases g i <;> cases bitSum t f <;> cases bitSum t g <;> 
        decide
     
    theorem bitEq {I : Type} (is : List I) (f g : I  ->  Bool)
        (e : forall  i, f i = g i) : bitSum is f = bitSum is g := by rw [funext e]
     
    theorem recover {I L : Type} (cols : L  ->  List I)
        (p : I  ->  L) (X : L  ->  I  ->  Bool) (D : I  ->  I  ->  Bool)
        (privateRow : forall  j, cols (p j) = [j])
        (equation : forall  y j,
          (X y j ^^ bitSum (cols y) (X (p j))) =
            bitSum (cols y) (fun k => D k j)) :
        (forall  i j, D i j = (X (p i) j ^^ X (p j) i))  /\ 
        (forall  y j, X y j = bitSum (cols y) (fun k => X (p k) j)) := by
      have pair : forall  i j, D i j = (X (p i) j ^^ X (p j) i) := by
        intro i j
        have h := equation (p i) j
        rw [privateRow] at h
        simpa [bitSum] using h.symm
      refine <pair, ?_>
      intro y j
      have h := equation y j
      rw [bitEq _ _ _ (fun k => pair k j), linear] at h
      exact (show forall  a b c : Bool, (a ^^ c) = (b ^^ c)  ->  a = b from by 
        decide) _ _ _ h
     
    theorem expansion (a b c d e : Bool) :
        ((a ^^ b) ^^ (c ^^ d) ^^ e) =
        ((a ^^ c) ^^ (b ^^ d) ^^ e) := by
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide
    theorem positions (w used : Nat) (a : used+1 <= w)
        (b : w <= 57) : 58-w <= 57-used := by omega
    #print axioms linear
    #print axioms bitEq
    #print axioms recover
    #print axioms expansion
    #print axioms positions
    end S663

