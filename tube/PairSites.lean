import Cells16
import Orbit
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def fourPair (a b y z : ℝ) := two (a,y) (b,z)

theorem pair_cells {z : ℝ} (o : Order16 a b c d) (h : (y=c ∧ z=d) ∨ (y=d ∧ z=c)) :
    let f:=fourPair a b y z
    area f=cells16 a b c d (f a b) (f a c) (f a d) (f b c) (f b d) (f c d) := by
  let w : Bool → Edge := fun i=>if i then (b,z) else (a,y)
  have g {u v : ℝ} (aa : out16 u v a) (bb : out16 u v b)
      (cc : out16 u v c) (dd : out16 u v d) : Blank16 w [true,false] u v := by
    intro k _
    have p : out16 u v y ∧ out16 u v z:=by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨cc,dd⟩
      · exact ⟨dd,cc⟩
    cases k
    · exact ⟨aa,p.1⟩
    · exact ⟨bb,p.2⟩
  have l:=o
  obtain ⟨ha,ab,bc,cd,hd⟩:=l
  exact area16 o (g (Or.inr le_rfl) (Or.inr ab) (Or.inr (ab.trans bc)) (Or.inr (by linarith)))
    (g (Or.inl le_rfl) (Or.inr le_rfl) (Or.inr bc) (Or.inr (bc.trans cd)))
    (g (Or.inl ab) (Or.inl le_rfl) (Or.inr le_rfl) (Or.inr cd))
    (g (Or.inl (ab.trans bc)) (Or.inl bc) (Or.inl le_rfl) (Or.inr le_rfl))
    (g (Or.inl (by linarith)) (Or.inl (bc.trans cd)) (Or.inl cd) (Or.inl le_rfl))

theorem pair_data {z : ℝ} (ab : b-a=s) (ay : s≤|a-z|) (yb : s≤|y-b|)
    (yz : s≤|y-z|) (nn : 0≤s) :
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
    have w : base a b=s:=by rw [base,abs_sub_comm,ab,abs_of_nonneg nn]
    apply le_antisymm ((keep _ _ _ _ _ _).trans ((keep _ _ _ _ _ _).trans_eq w))
    change s≤min (onlyEdge (a,y) a b) (min (onlyEdge (a,y) a b+0+onlyEdge (a,y) z b)
      (onlyEdge (a,y) a z+0+onlyEdge (a,y) b b))
    exact le_min (mid b w.ge yb) (le_min
      (by linarith only [mid b w.ge yb,(one_pseudo a y).pos z b])
      (by linarith only [mid z ay yz,(one_pseudo a y).pos b b]))
  have h1 : f a z=s:=by linarith only [h.tri a b z,h.tri a z b,h.sym b z,r,q]
  have h2 : f b y=s:=by linarith only [h.tri b a y,h.tri b y a,h.sym a b,h.sym a y,l,q]
  exact ⟨q,l,h1,h2,r,by
    change f y z=s
    linarith only [h.tri y a z,h.tri a y z,h.sym a y,l,h1]⟩

theorem cross_matrix (o : Order16 a b c d) (l : b-a≤c-b) (r : b-a≤d-c) :
    let s:=b-a
    area (two (a,c) (b,d))=cells16 a b c d s 0 s s 0 s := by
  have t:=pair_cells o (y:=c) (z:=d) (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨_,ab,bc,cd,_⟩:=o
  obtain ⟨p,q,u,v,w,f⟩:=pair_data (a:=a) (b:=b) (y:=c) (z:=d) rfl
    (by linarith [neg_le_abs (a-d)]) (l.trans (le_abs_self _)) (by linarith [neg_le_abs (c-d)]) (sub_nonneg.mpr ab)
  dsimp only at t
  rw [p,q,u,v,w,f] at t
  exact t

theorem nest_matrix (o : Order16 a b c d) (r : b-a≤d-c) :
    let s:=b-a
    area (two (a,d) (b,c))=cells16 a b c d s s 0 0 s s := by
  have t:=pair_cells o (y:=d) (z:=c) (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨_,ab,bc,cd,_⟩:=o
  obtain ⟨p,q,u,v,w,f⟩:=pair_data (a:=a) (b:=b) (y:=d) (z:=c) rfl
    (by linarith [neg_le_abs (a-c)]) (by linarith [le_abs_self (d-b)]) (r.trans (le_abs_self _)) (sub_nonneg.mpr ab)
  have g : Pseudo (fourPair a b d c):=inserted (one_pseudo _ _) le_rfl _ _
  dsimp only at t
  rw [p,q,u,v,w,g.sym c d,f] at t
  exact t
#print axioms cross_matrix
#print axioms nest_matrix
end
end LimitPath
