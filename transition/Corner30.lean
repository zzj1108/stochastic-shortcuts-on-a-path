import Contest30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p t c d a x y z : ℝ}

theorem hderiv30 (t : ℝ) (o : Ordered4 a x y z) :
    HasDerivAt (fun r=>energy (triple a x y z) r)
      (starC false t t a x y z + t*speedH30 t a x y z) t := by
  unfold speedH30
  rw [hform a x y z t t,show (t+t)/2=t by ring]
  apply cubic_deriv30
  intro r
  rw [outer_cost o,hform a x y z r r,show (r+r)/2=r by ring]

theorem bderiv30 (t : ℝ) (o : admissible c d) :
    HasDerivAt (fun r=>energy (strip c d) r) (braidC t t c d + t*speedB30 t c d) t := by
  unfold speedB30
  rw [bform c d t t,show (t+t)/2=t by ring]
  apply cubic_deriv30
  intro r
  rw [(formula o r).2,bform c d r r,show (r+r)/2=r by ring]

theorem crossing30 (h : SwitchAt t) (o : OptimalB t c d) :
    ∃ L R : ℝ, HasDerivAt (fun r=>energy (layout30 t) r) L t ∧
      HasDerivAt (fun r=>energy (strip c d) r) R t ∧ 7/10000<L-R := by
  have w:=window_switch30 h
  have hp:=window_range30 w
  have r:=order30 hp
  have e:= (restricted_eq30 (hub_tie30 h)).symm.trans (restricted_eq30 (braid_tie30 h o))
  unfold layout30 at e
  rw [outer_cost r,(formula o.1 t).2] at e
  have v:=mul_left_cancel₀ hp.1.ne' (add_left_cancel e)
  have f:=hspeed30 w r (fun _ g=>hub_min30 hp g)
  have g:=bspeed30 w o
  refine ⟨_,_,hderiv30 t r,bderiv30 t o.1,?_⟩
  have k : 1/5<t:=by linarith [cut_order,h.1]
  linarith only [v,k,mul_lt_mul_of_pos_left f hp.1,mul_lt_mul_of_pos_left g hp.1]

theorem tangent30 {F G : ℝ→ℝ} {L : ℝ} (u : HasDerivAt G L t)
    (v : DifferentiableAt ℝ F t) (g : ∀ p,F p≤G p) (e : F t=G t) : L=deriv F t := by
  have h : IsLocalMin (fun p=>G p-F p) t := by
    filter_upwards with p
    linarith [g p]
  exact sub_eq_zero.mp (h.hasDerivAt_eq_zero (u.sub v.hasDerivAt))

theorem obstruction30 (h : SwitchAt t) {F : ℝ→ℝ} (k : ∀ r,F r≤restricted30 r)
    (e : F t=restricted30 t) : ¬DifferentiableAt ℝ F t := by
  intro f
  have hp:=window_range30 (window_switch30 h)
  obtain ⟨⟨c,d⟩,o,_⟩:=unique_braid hp.1 (by linarith [hp.2])
  change OptimalB t c d at o
  obtain ⟨L,R,l,r,j⟩:=crossing30 h o
  have a:=hub_tie30 h
  have b:=braid_tie30 h o
  have i:=tangent30 l f (fun p=>(k p).trans (restricted_le30 a.1 p)) (e.trans (restricted_eq30 a))
  have s:=tangent30 r f (fun p=>(k p).trans (restricted_le30 b.1 p)) (e.trans (restricted_eq30 b))
  linarith only [j,i,s]

theorem corner30 (h : SwitchAt t) : ¬DifferentiableAt ℝ restricted30 t :=
  obstruction30 h (fun _=>le_rfl) rfl

#print axioms crossing30
#print axioms obstruction30
#print axioms corner30
end
end LimitPath
