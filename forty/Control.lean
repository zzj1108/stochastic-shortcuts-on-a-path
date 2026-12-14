import Normalize
import Batch
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Packed
open Finset Fast

noncomputable section

def val (a : P) (x : ℝ) := (a.s:ℝ) + a.t*x + a.u*x^2
def odds (p : ℝ) := p/(1-p)
def expected (a : P) (p : ℝ) :=
  p*(1-p)^2*a.s + p^2*(1-p)*a.t + p^3*a.u

theorem factor (v : P) {p : ℝ} (hp : p<1) :
    expected v p = p*(1-p)^2*val v (odds p) := by
  have h : (1:ℝ)-p ≠ 0 := by linarith
  unfold expected val odds
  field_simp
  ring

theorem rising {p q : ℝ} (h : p<q) (k : q<1) : odds p < odds q := by
  unfold odds
  rw [div_lt_div_iff₀ (by linarith) (by linarith)];nlinarith

theorem positive_odds {p : ℝ} (h : 0<p) (k : p<1) : 0 < odds p :=
  div_pos h (sub_pos.mpr k)

def top (a : P) (x : ℝ) :=
  feasible a ∧ ∀ w, feasible w → val w x ≤ val a x

def optimal (a : P) (p : ℝ) :=
  feasible a ∧ ∀ w, feasible w → expected w p ≤ expected a p

theorem optimal_iff {p : ℝ} (h : 0<p) (k : p<1) (a : P) :
    optimal a p ↔ top a (odds p) := by
  have hh : 0<p*(1-p)^2 := mul_pos h (pow_pos (sub_pos.mpr k) _)
  have cancel (x y : ℝ) : p*(1-p)^2*x ≤ p*(1-p)^2*y ↔ x ≤ y :=
    ⟨fun d => le_of_mul_le_mul_left d hh,fun d => mul_le_mul_of_nonneg_left d hh.le⟩
  simp only [optimal,top,fun v => factor v k,cancel]


def west : P := ⟨11015,15739,6293⟩
def core : P := ⟨10881,15805,6289⟩
def shift : P := ⟨10746,15862,6283⟩
def east : P := ⟨10607,15832,6292⟩

attribute [local irreducible] score

theorem west_triple : legal (5,24) (5,34) (14,34) ∧ score 40 (5,24) (5,34) (14,34)=west := by
  have h : legal (5,24) (5,34) (14,34) := by unfold legal ok;decide
  exact ⟨h,(packed_score (by decide : 40≤40) h.1 h.2.1 h.2.2.1).symm.trans (by decide +kernel)⟩

theorem west_ok : feasible west := ⟨_,_,_,west_triple⟩

theorem core_triple : legal (5,23) (5,34) (14,34) ∧ score 40 (5,23) (5,34) (14,34)=core := by
  have h : legal (5,23) (5,34) (14,34) := by unfold legal ok;decide
  exact ⟨h,(packed_score (by decide : 40≤40) h.1 h.2.1 h.2.2.1).symm.trans (by decide +kernel)⟩

theorem core_ok : feasible core := ⟨_,_,_,core_triple⟩

theorem shift_triple : legal (5,23) (5,34) (15,34) ∧ score 40 (5,23) (5,34) (15,34)=shift := by
  have h : legal (5,23) (5,34) (15,34) := by unfold legal ok;decide
  exact ⟨h,(packed_score (by decide : 40≤40) h.1 h.2.1 h.2.2.1).symm.trans (by decide +kernel)⟩

theorem shift_ok : feasible shift := ⟨_,_,_,shift_triple⟩

theorem east_triple : legal (4,23) (4,34) (15,34) ∧ score 40 (4,23) (4,34) (15,34)=east := by
  have h : legal (4,23) (4,34) (15,34) := by unfold legal ok;decide
  exact ⟨h,(packed_score (by decide : 40≤40) h.1 h.2.1 h.2.2.1).symm.trans (by decide +kernel)⟩

theorem east_ok : feasible east := ⟨_,_,_,east_triple⟩

theorem filtered {e f g : Edge} (h : (e,f,g)∈exceptions) :
    score 40 e f g ∈ [west,core,shift,east] := by
  have c : ∀ t∈exceptions, (ok 40 t.1 ∧ ok 40 t.2.1 ∧ ok 40 t.2.2) ∧
      profile 40 t.1 t.2.1 t.2.2 ∈ [west,core,shift,east] := by
    unfold ok;decide +kernel
  obtain ⟨⟨u,v,w⟩,q⟩ := c (e,f,g) h
  exact (packed_score (by decide : 40≤40) u v w) ▸ (show profile 40 e f g ∈ _ from q)

theorem strict {v : P} {x : ℝ} (b : bounds v) (lo : 9/4 ≤ x) (hi : x ≤ 25/4) :
    val v x < val core x := by
  simp only [bounds,weigh_eq] at b
  obtain ⟨b₁,b₂,b₃⟩ := b
  have j : 16*(v.s:ℝ)+100*v.t+625*v.u < 5685221 := by exact_mod_cast b₁
  have k : 16*(v.s:ℝ)+36*v.t+81*v.u < 1252485 := by exact_mod_cast b₂
  have m : 16*(v.s:ℝ)+68*v.t+225*v.u < 2663861 := by exact_mod_cast b₃
  let r := 25-4*x
  let l := 4*x-9
  have id : 4096*(val core x-val v x) =
      r^2*(1252485-(16*(v.s:ℝ)+36*v.t+81*v.u)) +
      2*r*l*(2663861-(16*(v.s:ℝ)+68*v.t+225*v.u)) +
      l^2*(5685221-(16*(v.s:ℝ)+100*v.t+625*v.u)) := by
    norm_num [r,l,val,core];ring
  have rr : 0 ≤ r := by unfold r;linarith
  have ll : 0 ≤ l := by unfold l;linarith
  have pos : 0 < 4096*(val core x-val v x) := by
    rw [id]
    have mid := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) rr) ll) (sub_nonneg.mpr m.le)
    rcases rr.eq_or_lt with h|h
    · have y : 0 < l := by unfold r at h;unfold l;linarith
      exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr k.le)) mid)
        (mul_pos (pow_pos y _) (sub_pos.mpr j))
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_pos (pow_pos h _) (sub_pos.mpr k)) mid)
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr j.le))
  linarith

theorem all_winners {e f g : Edge} {x : ℝ} (d : legal e f g)
    (lo : 9/4 ≤ x) (hi : x ≤ 25/4) (t : top (score 40 e f g) x) : special e f g := by
  exact (outside checked d).resolve_left fun b=> not_le.mpr (strict b lo hi) (t.2 core core_ok)

theorem envelope {x : ℝ} {v : P} (d : feasible v) (lo : 9/4 ≤ x) (hi : x ≤ 25/4) :
    val v x < val core x ∨ v ∈ [west,core,shift,east] := by
  obtain ⟨e,f,g,h,rfl⟩ := d
  rcases outside checked h with b|⟨a,b,c,r,d,_⟩
  · exact Or.inl (strict b lo hi)
  · right;rw [d];exact filtered r

#print axioms all_winners
#print axioms envelope
end
end Packed
