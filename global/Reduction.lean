import Envelope
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Packed
open Finset

noncomputable section
variable {n : Nat} {L H : List P} {a b : P} {x : ℝ}

structure Hull (n : Nat) (H : List P) : Prop where
  real : ∀ w ∈ H, feasible n w
  outside : ∀ w, feasible n w → w ∉ H → ∀ x : ℝ, 0<x → ∃ v ∈ H, val w x < val v x

theorem strict_dom (d : a.s≤b.s ∧ a.t≤b.t ∧ a.u≤b.u) (hx : 0<x) :
    val a x ≤ val b x ∧ (a≠b → val a x < val b x) := by
  obtain ⟨i,j,k⟩ := d
  have i' : (a.s:ℝ)≤b.s := by exact_mod_cast i
  have j' : (a.t:ℝ)*x≤b.t*x :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast j) hx.le
  have k' : (a.u:ℝ)*x^2≤b.u*x^2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast k) (sq_nonneg _)
  unfold val
  refine ⟨add_le_add (add_le_add i' j') k',?_⟩
  intro ne
  rcases lt_or_eq_of_le i with r|r
  · have h : (a.s:ℝ)<b.s := by exact_mod_cast r
    linarith only [h,j',k']
  rcases lt_or_eq_of_le j with s|s
  · have h : (a.t:ℝ)*x<b.t*x := mul_lt_mul_of_pos_right (by exact_mod_cast s) hx
    linarith only [h,i',k']
  rcases lt_or_eq_of_le k with t|t
  · have h : (a.u:ℝ)*x^2<b.u*x^2 := mul_lt_mul_of_pos_right (by exact_mod_cast t) (pow_pos hx _)
    linarith only [h,i',j']
  exact False.elim (ne (by cases a;cases b;congr))

abbrev Triple := Edge × Edge × Edge
abbrev Cert := P × P × Nat × Nat

def witnesses (n : Nat) (H : List P) (W : List Triple) :=
  ∀ w ∈ H, ∃ a ∈ W, legal n a.1 a.2.1 a.2.2 ∧ profile n a.1 a.2.1 a.2.2=w
def reduceTo (L H : List P) (C : List Cert) :=
  ∀ w ∈ L, w ∈ H ∨ ∃ c ∈ C, c.1∈H ∧ c.2.1∈H ∧ cut w c.1 c.2.1 c.2.2.1 c.2.2.2

theorem of_data {W : List Triple} {C : List Cert} (hn : n≤26)
    (covering : covers n L) (wits : witnesses n H W) (reduces : reduceTo L H C) :
    Hull n H := by
  constructor
  · intro w hw
    obtain ⟨a,_,l,r⟩ := wits w hw
    exact ⟨a.1,a.2.1,a.2.2,l,(packed_score hn l.1 l.2.1 l.2.2.1).symm.trans r⟩
  · intro w fw ow x hx
    obtain ⟨v,hv,d⟩ := covering w fw
    have s := strict_dom d hx
    rcases reduces v hv with h|⟨c,_,l,r,k⟩
    · exact ⟨v,h,s.2 (by rintro rfl;contradiction)⟩
    rcases exclude k hx with p|p
    · exact ⟨_,l,s.1.trans_lt p⟩
    · exact ⟨_,r,s.1.trans_lt p⟩

theorem Hull.iff_top (d : Hull n H) (hx : 0<x) :
    top n a x ↔ a∈H ∧ ∀ w ∈ H, val w x ≤ val a x := by
  constructor
  · rintro ⟨fa,h⟩
    refine ⟨?_,fun w hw => h w (d.real w hw)⟩
    by_contra ow
    obtain ⟨v,hv,lt⟩ := d.outside a fa ow x hx
    exact (not_lt.mpr (h v (d.real v hv))) lt
  · rintro ⟨ha,h⟩
    refine ⟨d.real _ ha,?_⟩
    intro w fw
    by_cases hw : w ∈ H
    · exact h w hw
    obtain ⟨v,hv,lt⟩ := d.outside w fw hw x hx
    exact lt.le.trans (h v hv)

def ordered (H : List P) := ∀ a∈H, ∀ b∈H, a.s≤b.s ∨ a.u≤b.u

theorem coefficients {c d e x y z : ℝ} (hx : 0<x) (h : x<y) (k : y<z)
    (l : 0≤c+d*x+e*x^2) (m : c+d*y+e*y^2<0) (r : 0≤c+d*z+e*z^2) :
    0<c ∧ 0<e := by
  have i : d+e*(x+y)<0 := by
    by_contra! hi
    nlinarith only [l,m,mul_nonneg (sub_nonneg.mpr h.le) hi]
  have j : 0<d+e*(y+z) := by
    by_contra! hj
    nlinarith only [m,r,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k.le) hj]
  have he : 0<e := by
    by_contra! hh
    nlinarith only [i,j,mul_nonpos_of_nonpos_of_nonneg hh (sub_nonneg.mpr (h.trans k).le)]
  have hi : d+e*x<0 := by nlinarith only [i,mul_pos he (hx.trans h)]
  exact ⟨by nlinarith only [l,mul_neg_of_neg_of_pos hi hx],he⟩

theorem no_return (d : Hull n H) (ord : ordered H) : ¬ returns n := by
  rintro ⟨a,p,q,r,hp,h,k,hr,lp,mq,rr⟩
  have qp := hp.trans h
  have qr := k.trans hr
  have pp := h.trans qr
  rw [optimal_iff hp pp] at lp
  rw [optimal_iff qp qr,d.iff_top (positive_odds qp qr)] at mq
  rw [optimal_iff (qp.trans k) hr] at rr
  have ma := ((d.iff_top (positive_odds hp pp)).mp lp).1
  have bad : ¬ ∀ b∈H, val b (odds q)≤val a (odds q) := fun s => mq ⟨ma,s⟩
  push_neg at bad
  obtain ⟨b,mb,m⟩ := bad
  have l := lp.2 b (d.real _ mb)
  have t := rr.2 b (d.real _ mb)
  unfold val at l m t
  have co := coefficients (c:=(a.s:ℝ)-b.s) (d:=(a.t:ℝ)-b.t) (e:=(a.u:ℝ)-b.u)
    (positive_odds hp pp) (rising h qr) (rising k hr)
    (by linarith only [l]) (by linarith only [m]) (by linarith only [t])
  have hs : b.s<a.s := by exact_mod_cast (sub_pos.mp co.1)
  have hu : b.u<a.u := by exact_mod_cast (sub_pos.mp co.2)
  have ho := ord a ma b mb
  omega

#print axioms no_return
end
end Packed
