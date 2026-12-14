import Integral
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

structure Profile where
  s : ℕ
  t : ℕ
  u : ℕ
  deriving DecidableEq, Repr

namespace Profile
def poly (v : Profile) : Quad :=
  ⟨(v.s:ℤ)-v.t+v.u, (v.t:ℤ)-2*v.s, v.s⟩
def gain (v : Profile) (p : ℝ) :=
  p*(1-p)^2*v.s+p^2*(1-p)*v.t+p^3*v.u
def costate (v : Profile) (p : ℝ) := v.poly.val p
def allowed (H : ℕ) (v : Profile) := v.s≤v.t ∧ v.t≤3*v.u ∧ v.u≤H

theorem form (v : Profile) (p : ℝ) :
    v.costate p=(1-p)^2*v.s+p*(1-p)*v.t+p^2*v.u := by
  simp [costate,poly,Quad.val];ring

theorem normalize (v : Profile) (p : ℝ) : v.gain p=p*v.costate p := by
  rw [form];unfold gain;ring

theorem coeff (v : Profile) : (v.poly.a:ℝ)=(v.s:ℝ)-v.t+v.u := by simp [poly]

variable {H : ℕ} {v w : Profile} {p q r : ℝ}

theorem bounds (h : allowed H v) :
    (v.s:ℝ)≤v.t ∧ (v.t:ℝ)≤3*v.u ∧ (v.u:ℝ)≤H := by
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2.1,by exact_mod_cast h.2.2⟩

theorem bend (h : allowed H v) : -2*(H:ℝ) ≤ v.poly.a ∧ (v.poly.a:ℝ) ≤ H := by
  rw [coeff];obtain ⟨a,b,c⟩ := bounds h
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) v.s]

def potential (H : ℕ) (v : Profile) (p : ℝ) := v.poly.slope p + 4*H*p

theorem mono (h : allowed H v) (d : p≤q) : potential H v p≤potential H v q := by
  unfold potential Quad.slope
  nlinarith only [mul_nonneg (sub_nonneg.mpr (bend h).1) (sub_nonneg.mpr d)]

theorem limits (h : allowed H v) (l : 0≤p) (r : p≤1) :
    -3*(H:ℝ) ≤ potential H v p ∧ potential H v p ≤ 6*H := by
  obtain ⟨a,b,c⟩ := bounds h
  constructor
  · apply le_trans _ (mono h l)
    simp [potential,Quad.slope,poly];linarith
  · apply le_trans (mono h r)
    simp [potential,Quad.slope,poly];linarith [Nat.cast_nonneg (α:=ℝ) v.t]

theorem step (a : allowed H v) (b : allowed H w) (pos : 0<p) (d : p<q)
    (l : w.gain p < v.gain p) (r : v.gain q < w.gain q) :
    potential H v p + 1 ≤ potential H w q := by
  rw [normalize,normalize] at l r
  have h : (w.poly.gap v.poly).val p < 0 := by
    rw [Quad.val_gap];exact sub_neg.mpr (lt_of_mul_lt_mul_left l pos.le)
  have k : 0 < (w.poly.gap v.poly).val q := by
    rw [Quad.val_gap];exact sub_pos.mpr (lt_of_mul_lt_mul_left r (pos.trans d).le)
  rcases Quad.crossing d h k with j|j
  · rw [Quad.slope_gap] at j
    have s := mono b d.le
    unfold potential at *
    linarith only [s,j]
  · rw [Quad.slope_gap] at j
    have s := mono a d.le
    unfold potential at *
    linarith only [s,j]

theorem width (b : allowed H w) (pos : 0<p) (d : p<q) (e : q<r)
    (l : w.gain p ≤ v.gain p) (m : v.gain q < w.gain q) (t : w.gain r ≤ v.gain r) :
    1 ≤ ((v.poly.a:ℝ)+2*H)*(r-p) := by
  rw [normalize,normalize] at l m t
  have i : (w.poly.gap v.poly).val p ≤ 0 := by
    rw [Quad.val_gap];exact sub_nonpos.mpr (le_of_mul_le_mul_left l pos)
  have j : 0 < (w.poly.gap v.poly).val q := by
    rw [Quad.val_gap];exact sub_pos.mpr (lt_of_mul_lt_mul_left m (pos.trans d).le)
  have k : (w.poly.gap v.poly).val r ≤ 0 := by
    rw [Quad.val_gap];exact sub_nonpos.mpr (le_of_mul_le_mul_left t (pos.trans (d.trans e)))
  apply le_trans (Quad.excursion d e i j k)
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (d.trans e).le)
  simp only [Quad.gap,Int.cast_sub];linarith only [(bend b).1]
end Profile

def Best (P : Profile → Prop) (v : Profile) (p : ℝ) :=
  P v ∧ ∀ w, P w → w.gain p ≤ v.gain p
def Leads (P : Profile → Prop) (v : Profile) (p : ℝ) :=
  P v ∧ ∀ w, P w → w ≠ v → w.gain p < v.gain p

structure Changes (P : Profile → Prop) (w : ℕ → Profile) (x : ℕ → ℝ) (m : ℕ) : Prop where
  inside : ∀ i, i≤m → 0<x i ∧ x i<1
  lead : ∀ i, i≤m → Leads P (w i) (x i)
  diff : ∀ i, i<m → x i<x (i+1) ∧ w i≠w (i+1)

structure Returns (P : Profile → Prop) (v : Profile) (x y : ℕ → ℝ) (m : ℕ) : Prop where
  inside : ∀ i, i≤m → 0<x i ∧ x i<1
  win : ∀ i, i≤m → Best P v (x i)
  loss : ∀ i, i<m → x i<y i ∧ y i<x (i+1) ∧ ¬Best P v (y i)

variable {H m : ℕ} {P : Profile → Prop} {x y : ℕ → ℝ}

theorem change_bound (ok : ∀ v, P v → Profile.allowed H v) {w : ℕ → Profile}
    (s : Changes P w x m) : m ≤ 9*H := by
  have valid (i : ℕ) (h : i≤m) := ok _ (s.lead i h).1
  have acc (i : ℕ) (h : i≤m) :
      Profile.potential H (w 0) (x 0) + i ≤ Profile.potential H (w i) (x i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have k : i<m := h
      obtain ⟨d,ne⟩ := s.diff i k
      have st := Profile.step (valid i k.le) (valid _ h) (s.inside i k.le).1 d
        ((s.lead i k.le).2 _ (s.lead _ h).1 ne.symm) ((s.lead _ h).2 _ (s.lead i k.le).1 ne)
      rw [Nat.cast_succ];linarith only [st,ih k.le]
  have ends (i : ℕ) (h : i≤m) := Profile.limits (valid i h) (s.inside i h).1.le (s.inside i h).2.le
  have out : (m:ℝ)≤9*H := by linarith only [(ends 0 (by omega)).1,acc m le_rfl,(ends m le_rfl).2]
  exact_mod_cast out

theorem return_budget (ok : ∀ v, P v → Profile.allowed H v) {v : Profile}
    (s : Returns P v x y m) : (m:ℝ) ≤ ((v.poly.a:ℝ)+2*H)*(x m-x 0) := by
  have acc (i : ℕ) (h : i≤m) : (i:ℝ) ≤ ((v.poly.a:ℝ)+2*H)*(x i-x 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have k : i<m := h
      obtain ⟨d,e,bad⟩ := s.loss i k
      have miss : ¬ ∀ w, P w → w.gain (y i) ≤ v.gain (y i) :=
        fun f => bad ⟨(s.win i k.le).1,f⟩
      push_neg at miss
      obtain ⟨w,pw,lt⟩ := miss
      have z := Profile.width (ok w pw) (s.inside i k.le).1 d e
        ((s.win i k.le).2 w pw) lt ((s.win _ h).2 w pw)
      rw [Nat.cast_succ];linarith only [ih k.le,z]
  exact acc m le_rfl

theorem return_bound (ok : ∀ v, P v → Profile.allowed H v) {v : Profile}
    (s : Returns P v x y m) (h : 0<H) : m < 3*H := by
  have b := Profile.bend (ok _ (s.win m le_rfl).1)
  have k : x m-x 0<1 := by linarith only [(s.inside 0 (by omega)).1,(s.inside m le_rfl).2]
  have t : (m:ℝ)<3*H := by
    by_cases z : m=0
    · subst m;rw [Nat.cast_zero];positivity
    have e := return_budget ok s
    have hp : 0<(v.poly.a:ℝ)+2*H := by
      apply lt_of_le_of_ne (by linarith only [b.1])
      intro ha
      have g : (v.poly.a:ℝ)+2*H=0 := ha.symm
      rw [g,zero_mul] at e
      have hm : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
      linarith
    nlinarith only [e,b.2,mul_pos hp (sub_pos.mpr k)]
  exact_mod_cast t
#print axioms change_bound
#print axioms return_budget
#print axioms return_bound
end Reentry
