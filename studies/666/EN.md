# Angle conservation and endpoint budgets for real deviations

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Suppose the even-transport count e is even at every nonedge. For any real baseline c, the endpoints of b tables deviating from c number at most b. We decompose losses center by center to identify local shapes needed for near equality.

## 1   From transport to real matrices

Take a graph with parameters (3250,57,0,1). Sections 1 to 3 of Study 638 use even e to obtain a signed real adjacency matrix G whose transpose is itself or its negative. Put M equal to its Gram matrix minus 57 times the identity. It is supported on nonedges with entries the matching signs.

    f(xz)=e(xz)-c      Q=M^2-(2c-3025)M-3192I

On a nonedge, multiplying the entry of M squared by the matching sign gives 55 positive concentric terms plus the signed sum of 3080 separated choices. Thus Q has nonedge entries twice f times the corresponding sign. The diagonal vanishes and Q commutes with G since M is polynomial in G.

## 2   A flow equal in both directions

Compare QG and GQ at a host edge xy. Triangle exclusion leaves only nonedges in the other terms. For z adjacent to y the xz entry of M is G(yx)G(yz). Multiplication by G(zy) cancels the reversal sign twice and leaves G(xy). Similarly on the other side,

    F(x,y)=sum_{z in N(y) minus x} f(xz)=F(y,x)

Every exceptional pair forms one weighted edge in a unique neighborhood. In the angle graph at y the weighted degree of x is F(x,y). Negative weights allow cancellation. A vertex incident to a single nonzero edge cannot cancel.

## 3   Local and global losses

At center y let t count edges, l count vertices of nonzero weighted degree, and n count other nonisolated vertices. The latter have ordinary degree at least two. Hence

    2t >= l+2n      t >= n + 1_{l>0} + floor(max(l-1,0)/2)

Let S be the exceptional endpoints. An endpoint participating in nonzero flow is itself a center with nonzero flow by symmetry and can use its indicator. Every other endpoint has at least one incidence of zero sum in an angle graph and uses one such incidence. These resources are disjoint. Summation gives

    card(S) + sum_y floor(max(l_y-1,0)/2) <= b

More precisely the gap comprises unused zero incidences and the local slack of the second inequality. Equality of endpoint count and b forces at most two nonzero flows per center. Each active point outside the flow occurs in exactly one angle graph and a flow vertex cannot have a zero incidence.

## 4   Scope and checks

The intended baseline is 1540. No common sign of f or bound on correction counts is used. Lean proves local slack, finite summation and equality accounting. The program enumerates all signed unit-weight angle graphs through five vertices, including both cancellable and noncancellable inputs.

## Signed angle graphs

Weights are plus or minus one. Exclude isolates and minimize slack by number of nonzero flows.

       v   l   n   min  at min     total
       2   2   0     0        2         2
       3   1   2     0        6         6
       3   2   1     0        6         6
       3   3   0     1        6         8
       4   0   4     0        6         6
       4   2   2     0       24       156
       4   3   1     1       48       240
       4   4   0     1       12       234
       5   0   5     1       30        42
       5   1   4     0      120       420
       5   2   3     0      120      4020
       5   3   2     1      480     13140
       5   4   1     1      120     22320
       5   5   0     2      120     15706

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P666.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S666
    def cost (l n : Nat) := n + if l = 0 then 0 else 1
    theorem angle (l n e : Nat)
        (hand : l+2*n <= 2*e) : cost l n <= e := by
      unfold cost
      split <;> omega
    theorem surcharge (l n e : Nat) (hand : l+2*n <= 2*e) :
        cost l n + (l-1)/2 <= e := by
      unfold cost
      split <;> omega
    theorem sumBudget (a : List (Nat  x  Nat  x  Nat))
        (h : forall  x  in  a, x.1 + 2*x.2.1 <= 2*x.2.2) :
        (a.map (fun x => cost x.1 x.2.1 + (x.1-1)/2)).sum <=
        (a.map (fun x => x.2.2)).sum := by
      induction a with
      | nil => simp
      | cons x xs ih =>
        have e := surcharge _ _ _ (h x (by simp))
        have t := ih fun y hy => h y (by simp [hy])
        simp only [List.map_cons,List.sum_cons]
        omega
    theorem incidence (s centers zeros extra b : Nat)
        (cover : s <= centers+zeros)
        (budget : centers+zeros+extra <= b) : s+extra <= b := by omega
    theorem tight (s centers zeros extra b : Nat)
        (cover : s <= centers+zeros)
        (budget : centers+zeros+extra <= b) (equal : b=s) :
        extra=0  /\  centers+zeros=s := by omega
    #print axioms angle
    #print axioms surcharge
    #print axioms sumBudget
    #print axioms incidence
    #print axioms tight
    end S666

