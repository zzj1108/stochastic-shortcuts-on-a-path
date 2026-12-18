import Relabel33
import Sites33
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Split33
open Spread32

variable {p : Rate} {X Y : Site} {u : Trio}
theorem localize (hp : Local p) (h : Win u p) :
    ∃ a b c d x y : ℝ, zone16 a b c d x y ∧ Orbit18 (layout16 a b c d x y) u := by
  obtain ⟨a,b,c,d,k⟩:=core_exists16
  have e:=h.2 _ (local16 k).1
  have f:=(abs_le.mp (compareQ hp u (braid a b c d))).1
  unfold eps at f
  have q : energy u (1/4) ≤ Audit18.cutoff := by
    linarith only [e,f,margin18,(bounds16 k).2]
  obtain ⟨i,j,l,m,x,y,t,w,_⟩:=tube18 k h.1 q
  exact ⟨i,j,l,m,x,y,t,w⟩

theorem merge {a b c d x y : ℝ} (hp : Local p) (g : zone16 a b c d x y)
    (h : Win (layout16 a b c d x y) p) : x=a ∧ y=d := by
  let w:=layout16 a b c d x y
  let v:=braid a b c d
  let e:=|x-a|+|y-d|
  have r : Spread32.Near w v e := by
    have l:=abs_nonneg (x-a)
    have j:=abs_nonneg (y-d)
    intro i
    rcases cover3 0 1 2 i (by unfold Order3;decide) with rfl|rfl|rfl
    · change |a-a|≤e ∧ |c-c|≤e
      simp only [sub_self,abs_zero,e]; constructor <;> positivity
    · change |x-a|≤e ∧ |y-d|≤e
      exact ⟨le_add_of_nonneg_right j,le_add_of_nonneg_left l⟩
    · change |b-b|≤e ∧ |d-d|≤e
      simp only [sub_self,abs_zero,e];constructor <;> positivity
  have z:=(abs_le.mp (rate_bound hp q_local (s:=eps) hp (data_close r))).1
  rw [eqQ,eqQ] at z
  have f:=saves16 (by norm_num [prob16] : prob16 (1/4)) g
  have t : cost w p ≤ cost v p := h.2 _ (skew_bound (order16 g.1) (p:=0) le_rfl zero_le_one).1
  unfold w v e eps at *
  have a₀:=abs_nonneg (x-a)
  have b₀:=abs_nonneg (y-d)
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp (by linarith only [a₀,b₀,t,z,f])),
         sub_eq_zero.mp (abs_eq_zero.mp (by linarith only [a₀,b₀,t,z,f]))⟩

theorem tight_win (hp : Local p) (r : Region X) (w : Win (wire X) p) : Tight X := by
  obtain ⟨a,b,c,d,k⟩:=core_exists16
  let Y:=site a b c d
  have bnd : Within Y refSite (4/10^12) := by
    obtain ⟨h,i,j,l⟩:=pinpoint16 k
    exact within4 h.le i.le j.le l.le
  obtain ⟨D,d₀,near,n⟩:=largest X Y
  have e:=w.2 (wire Y) (local16 k).1
  have z:=(abs_le.mp (rate_bound hp q_local (s:=eps) hp (data_close near.wires))).1
  rw [eqQ,eqQ] at z
  have u : energy (wire Y) (1/4)+sq X Y/48≤energy (wire X) (1/4) := by
    have g:zone16 (X 0) (X 1) (X 2) (X 3) (X 0) (X 3):=⟨r,r.1,r.2.2.2⟩
    have j:=sharp16 k g
    simp only [sub_self,abs_zero,add_zero,mul_zero] at j
    change energy (braid a b c d) (1/4) + norm16 (a-X 0) (b-X 1) (c-X 2) (d-X 3)/48 ≤
      energy (layout16 (X 0) (X 1) (X 2) (X 3) (X 0) (X 3)) (1/4)
    unfold norm16 at j ⊢;linarith only [j]
  have g : D≤1728*eps := by
    by_contra! j
    linarith only [u,n,z,e,mul_lt_mul_of_pos_right j (show 0<D by unfold eps at j;linarith)]
  intro i
  exact ((near.add bnd) i).trans (by unfold eps at g;linarith)

theorem decompose (hp : Local p) (h : Win u p) :
    ∃ X : Site, ∃ t : Bool × Label18, Tight X ∧ rep18 (wire X) t=u ∧
      Win (wire X) (p ∘ t.2.symm) := by
  obtain ⟨a,b,c,d,x,y,r,m⟩:=localize hp h
  obtain ⟨t,eq⟩:=extract_rep m
  have z:=(win_rep t).mp (eq.symm ▸ h : Win (rep18 (layout16 a b c d x y) t) p)
  obtain ⟨rfl,rfl⟩:=merge (hp.perm _) r z
  exact ⟨site x b c y,t,tight_win (hp.perm _) (X:=site x b c y) r.1 z,eq,z⟩

#print axioms merge
#print axioms tight_win
#print axioms decompose
end Split33
end
end LimitPath
