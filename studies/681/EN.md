# Even transport counts force divisibility by four on every edge

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree 57 Moore graph suppose the number of even permutations in every separated transport table is even. The signed matrix recovered from matchings then has quartic residual divisible by four on every edge. This holds for both symmetric and skew signings without any restriction on the number of deviations from 1540.

## 1   First obtain a congruence on nonedges

Take a simple graph with parameters (3250,57,0,1). For a nonedge xy let e count the even transports among 3080 separated choices. Sections 1 to 3 of Study 638 recover a signed adjacency G with transpose eps times G, where eps is either sign. As in Study 666 put

    M=eps G^2-57I       Q=M^2-55M-3192I=G^4-169 eps G^2+3192I

The matrix Q is symmetric, zero on the diagonal and commutes with G. On nonedges its entries are twice the deviation multiplied by the matching sign,

    Q(x,y)=2(e(x,y)-1540)M(x,y)

Thus only host edge entries of Q survive modulo four. Neither sizes nor signs of the deviations enter.

## 2   Transfer across an angle

On directed edges write h(x,y) for Q(x,y) divided by G(x,y). Triangle and quadrangle exclusion identify length-four connecting walks with pentagons through the edge. Choose one other neighbor at each end and close by the unique common neighbor. There are 3136 signed unit terms, so the ratio is even.

Take a two-step path x,y,z. Its endpoints are nonadjacent. Commutation there leaves one common neighbor modulo four.

    G(x,y)G(y,z) (h(x,y)-h(y,z)) = 0   mod 4

Both factors are units. Reversal can at most negate a ratio and negation preserves even residues modulo four. All 57 outgoing ratios at any vertex have one residue.

## 3   Removing residue two at a vertex

For a symmetric signing a negative pentagon through a fixed vertex contributes once on each of its two incident edges. If a such negative pentagons pass through it, flipping each contribution from positive to negative decreases the sum by two. The sum is

    57(3136)-4a

For a skew signing reversal around a pentagon flips five signs. The two outgoing contributions are opposite and sum to zero. Equivalently the fifth power of G is skew. Thus both cases have sum divisible by four. Since 57 is coprime to four, the common residue is zero.

## 4   Relation to sparsity assumptions

Study 673 excluded residue two on a connected core with small deviation support. Here exclusion is global, so an edge ratio can be selected before estimating support. Equality as integers does not follow.

Lean checks unit cancellation, reversal, list summation and the odd degree conclusion. The program changes six edge signs on the cubic graph and checks by matrix multiplication. The pentagon correspondence and recovery of the signing are in the argument and cited studies.

## Both sign conventions in degree three

Vary six signs. Count entries nonzero modulo four. The quadratic coefficient is seven in degree three.

      eps   nonedge      edge    tests
        1       14         8       60
        1       30         0        4
       -1       10        10       24
       -1       18         6       40

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P681.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S681
    theorem cancelUnit (x y a b : Int)
        (hx : x=1  \/  x= -1) (hy : y=1  \/  y= -1)
        (h : (x*y*a-x*y*b)%4=0) : a%4=b%4 := by
      rcases hx with h1|h1 <;> rcases hy with h2|h2 <;>
        simp [h1,h2] at h <;> omega
    theorem step (x y : Int) (h : (x-y)%4=0) : x%4=y%4 := by omega
    theorem path (xs : List Int) (a : Int)
        (h : forall  u  in  xs, u%4=a%4) : xs.sum%4=((xs.length:Int)*a)%4 := by
      induction xs with
      | nil => simp
      | cons x t ih =>
        have l := h x (by simp)
        have b := ih (fun y k => h y (by simp [k]))
        simp only [List.sum_cons,List.length_cons,Int.natCast_add,
          Int.natCast_one,Int.add_mul,Int.one_mul]
        omega
    theorem oddDegree (xs : List Int) (a : Int)
        (h : forall  u  in  xs, u%4=a%4) (s : xs.sum%4=0)
        (d : xs.length=57) : a%4=0 := by
      have e := path xs a h
      rw [d] at e
      norm_cast at e
      omega
    theorem symCount (a t : Int) (s : a=57*3136-4*t) : a%4=0 := by omega
    theorem skewReverse (x : Int) (h : x%2=0) : (-x)%4=x%4 := by omega
    #print axioms cancelUnit
    #print axioms step
    #print axioms path
    #print axioms oddDegree
    #print axioms symCount
    #print axioms skewReverse
    end S681

