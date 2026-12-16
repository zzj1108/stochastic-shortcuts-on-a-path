import PairSites
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

theorem data17 {z : ℝ} (ab : s≤|a-b|) (ay : s≤|a-z|) (yb : s≤|y-b|)
    (yz : s≤|y-z|)
    (u : |a-b|=s ∨ |y-b|=s ∨ |y-z|=s) :
    let f:=fourPair a b y z
    f a b=s ∧ f a y=0 ∧ f a z=s ∧ f b y=s ∧ f b z=0 ∧ f y z=s := by
  let f:=fourPair a b y z
  have h : Pseudo f:=inserted (one_pseudo _ _) le_rfl _ _
  have l : f a y=0:=le_antisymm ((keep (onlyEdge (a,y)) 0 b z a y).trans
    (toll initial a y 0)) (h.pos ..)
  have r : f b z=0:=le_antisymm (toll (one_pseudo a y) b z 0) (h.pos ..)
  have mid (x : ℝ) (i : s≤|a-x|) (j : s≤|y-x|) : s≤onlyEdge (a,y) a x := by
    change s≤min |a-x| (min (|a-a|+0+|y-x|) (|a-y|+0+|a-x|))
    exact le_min i (le_min (by linarith [abs_nonneg (a-a)]) (by linarith [abs_nonneg (a-y)]))
  have q : f a b=s := by
    have a1 : f a b≤|a-b|:=(keep _ _ _ _ _ _).trans (keep _ _ _ _ _ _)
    have a2 : f y b≤|y-b|:=(keep _ _ _ _ _ _).trans (keep _ _ _ _ _ _)
    have a3 : f y z≤|y-z|:=(keep _ _ _ _ _ _).trans (keep _ _ _ _ _ _)
    apply le_antisymm
    · rcases u with e|e|e
      · exact a1.trans e.le
      · exact (h.tri a y b).trans (by linarith only [l,a2,e])
      · have t:=h.tri a y z
        have p:=h.tri a z b
        change f a y=0 at l
        change f b z=0 at r
        linarith only [t,p,l,r,a3,e,h.sym z b]
    change s≤min (onlyEdge (a,y) a b) (min (onlyEdge (a,y) a b+0+onlyEdge (a,y) z b)
      (onlyEdge (a,y) a z+0+onlyEdge (a,y) b b))
    exact le_min (mid b ab yb) (le_min
      (by linarith only [mid b ab yb,(one_pseudo a y).pos z b])
      (by linarith only [mid z ay yz,(one_pseudo a y).pos b b]))
  have h1 : f a z=s:=by linarith only [h.tri a b z,h.tri a z b,h.sym b z,r,q]
  have h2 : f b y=s:=by linarith only [h.tri b a y,h.tri b y a,h.sym a b,h.sym a y,l,q]
  exact ⟨q,l,h1,h2,r,by
    change f y z=s
    linarith only [h.tri y a z,h.tri a y z,h.sym a y,l,h1]⟩

#print axioms data17
end
end LimitPath
