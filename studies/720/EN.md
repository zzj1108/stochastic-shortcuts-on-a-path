# The 872 bound for positive odd support

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree-57 diameter-two Moore graph, a nonempty set of tables with odd even-transport count has size at least 872. This requires neither vanishing corrections nor prior knowledge of the direction graph.

## II   Adaptive covers of odd tables

Suppose the odd-table total B is positive and at most 870. The nonzero cut cost of Study 660 applies directly to odd tables since their neighbourhood graphs differ from odd corrections by sums of even-degree triangles. Thus D is symmetric. Two compressions handle H and D.

## First endpoints, then directions

Studies 711 through 716 charge exterior closed neighbourhoods and exclude edges with both degrees at most 28. The odd-table graph H has even degrees, hence vertices of degree at least 30 cover it. Study 717 finds a minimal such cover of size at most 29.

Studies 718 and 719 give incompatible upper and lower requirements for any surviving exterior direction edge. The same cover therefore covers H and D. The recovery theorem of Study 665 forces H empty, contradicting the hypothesis. Parity in Study 651 excludes 871.

## Consequence for copies

Let P count induced Petersen copies and m odd corrections. Each odd table needs odd copy multiplicity or an odd correction. Each copy has thirty nonadjacent pairs, so

    B > 0  ==>  30P+m >= B >= 872

With no copies this still permits large m. The result raises the cost of zero copies.

## Scope of verification

Lean combines exclusion interfaces for light edges, heavy covers and exterior directions. The collected proof links these to earlier quantitative arguments.

Scan the even values starting at the previous floor, showing the corresponding linear copy estimate.

## Comparison to earlier floors

Scan the even values starting at the previous floor, showing the corresponding linear copy estimate.

       B    old permits   new permits   ceil(B/30)
     822              1             0           28
     824              1             0           28
     826              1             0           28
     828              1             0           28
     830              1             0           28
     832              1             0           28
     834              1             0           28
     836              1             0           28
     838              1             0           28
     840              1             0           28
     842              1             0           29
     844              1             0           29
     846              1             0           29
     848              1             0           29
     850              1             0           29
     852              1             0           29
     854              1             0           29
     856              1             0           29
     858              1             0           29
     860              1             0           29
     862              1             0           29
     864              1             0           29
     866              1             0           29
     868              1             0           29
     870              1             0           29
     872              1             1           30
     874              1             1           30

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P720.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S720
    theorem minimumCost (B k K q d : Nat) (r : k <= 28)
        (a : 2*q <= K) (b : d <= q)
        (p : 1740+K+(30-q)*(k-d) <= 2*B+2*k) :
        870 <= B  /\  (B=870  ->  q=k  /\  d=k  /\  K=2*q) := by
      by_cases h : q <= 27
      * have t := Nat.mul_le_mul_right (k-d) (show 3 <= 30-q by omega)
        omega
      by_cases u : q=28
      * rw [u] at p; omega
      * omega
    def need (g d : Nat) := (g-1)*(g-d)+(1+d^2)*d
    theorem grid : forall  w d : Fin 30, 0 < d.val  ->  d.val < w.val  -> 
        let g := 58-w.val
        870 < need g d.val  \/  (g+2)*(870-w.val*g) < 2*need g d.val := by
      decide +kernel
    theorem vanish (w d R B : Nat) (size : w <= 29)
        (pos : 0 < d) (hi : d < w) (b : B <= 870)
        (cost : need (58-w) d <= R) (h : R <= B)
        (cap : 2*R <= (58-w+2)*(B-w*(58-w))) : False := by
      have x := grid <w,by omega> <d,by omega> pos hi
      dsimp only at x
      have a := Nat.mul_le_mul_left (58-w+2)
        (show B-w*(58-w) <= 870-w*(58-w) by omega)
      omega
    def EitherCase (B : Nat) : Prop :=
      (exists  k q d K : Nat, 0 < k  /\  k <= 28  /\  d <= q  /\  2*q <= K  /\ 
        (0 < d  ->  2*q+26 <= K)  /\  1740+K+(30-q)*(k-d) <= 2*B+2*k)  \/ 
      (exists  w j R : Nat, w <= 29  /\  0 < j  /\  j < w  /\  need (58-w) j <= R  
        /\ 
        R <= B  /\  2*R <= (58-w+2)*(B-w*(58-w)))
    theorem oddFloor (B : Nat) (p : 0 < B) (e : B%2=0)
        (split : 0 < B  ->  B <= 870  ->  EitherCase B) : 872 <= B := by
      by_cases h : B <= 870
      * rcases split p h with <k,q,d,K,i,j,l,m,o,z>|<w,j,R,a,b,c,t,u,v>
        * obtain <r,s> := minimumCost B k K q d j m l z
          have a := s (by omega)
          omega
        * exact (vanish w j R B a b c h t u v).elim
      * omega
    theorem rate (B P m : Nat) (b : 872 <= B) (c : B <= 30*P+m) :
        872 <= 30*P+m  /\  (m <= 1  ->  30 <= P) := by omega
    #print axioms minimumCost
    #print axioms grid
    #print axioms vanish
    #print axioms oddFloor
    #print axioms rate
    end S720

