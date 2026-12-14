import Coverage
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Packed
open Finset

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

def top (n : Nat) (a : P) (x : ℝ) :=
  feasible n a ∧ ∀ w, feasible n w → val w x ≤ val a x

def optimal (n : Nat) (a : P) (p : ℝ) :=
  feasible n a ∧ ∀ w, feasible n w → expected w p ≤ expected a p

theorem optimal_iff {p : ℝ} (h : 0<p) (k : p<1) (n : Nat) (a : P) :
    optimal n a p ↔ top n a (odds p) := by
  have hh : 0<p*(1-p)^2 := mul_pos h (pow_pos (sub_pos.mpr k) _)
  have cancel (x y : ℝ) : p*(1-p)^2*x ≤ p*(1-p)^2*y ↔ x ≤ y :=
    ⟨fun d => le_of_mul_le_mul_left d hh,fun d => mul_le_mul_of_nonneg_left d hh.le⟩
  simp only [optimal,top,fun v => factor v k,cancel]

def returns (n : Nat) := ∃ a : P, ∃ p q r : ℝ,
  0<p ∧ p<q ∧ q<r ∧ r<1 ∧ optimal n a p ∧ ¬ optimal n a q ∧ optimal n a r

def Z (w : P) (m k : Nat) := k*k*w.s+k*m*w.t+m*m*w.u
def cut (w u v : P) (m k : Nat) :=
  0<m ∧ 0<k ∧ w.s≤u.s ∧ 2*k*w.s+m*w.t≤2*k*u.s+m*u.t ∧ Z w m k < Z u m k ∧
  w.u≤v.u ∧ k*w.t+2*m*w.u≤k*v.t+2*m*v.u ∧ Z w m k < Z v m k

private theorem left_cut (w u : P) (m k x : ℝ)
    (_hm : 0<m) (hx : 0<x) (h : k*x≤m)
    (h₀ : (w.s:ℝ)≤u.s) (h₁ : 2*k*w.s+m*w.t≤2*k*u.s+m*u.t)
    (h₂ : k*k*w.s+k*m*w.t+m*m*w.u<k*k*u.s+k*m*u.t+m*m*u.u) :
    val w x < val u x := by
  have id : m^2*(val u x-val w x) =
      (m-k*x)^2*(u.s-(w.s:ℝ)) +
      (m-k*x)*x*((2*k*u.s+m*u.t)-(2*k*w.s+m*w.t)) +
      x^2*((k*k*u.s+k*m*u.t+m*m*u.u)-(k*k*w.s+k*m*w.t+m*m*w.u)) := by
    unfold val;ring
  have hh : 0<m^2*(val u x-val w x) := by
    rw [id]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h₀))
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hx.le) (sub_nonneg.mpr h₁)))
      (mul_pos (pow_pos hx _) (sub_pos.mpr h₂))
  exact sub_pos.mp (pos_of_mul_pos_right hh (sq_nonneg _))

private theorem right_cut (w v : P) (m k x : ℝ)
    (_hk : 0<k) (h : m≤k*x)
    (h₀ : (w.u:ℝ)≤v.u) (h₁ : k*w.t+2*m*w.u≤k*v.t+2*m*v.u)
    (h₂ : k*k*w.s+k*m*w.t+m*m*w.u<k*k*v.s+k*m*v.t+m*m*v.u) :
    val w x < val v x := by
  have id : k^2*(val v x-val w x) =
      (k*x-m)^2*(v.u-(w.u:ℝ)) +
      (k*x-m)*((k*v.t+2*m*v.u)-(k*w.t+2*m*w.u)) +
      ((k*k*v.s+k*m*v.t+m*m*v.u)-(k*k*w.s+k*m*w.t+m*m*w.u)) := by
    unfold val;ring
  have hh : 0<k^2*(val v x-val w x) := by
    rw [id]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h₀))
        (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₁))) (sub_pos.mpr h₂)
  exact sub_pos.mp (pos_of_mul_pos_right hh (sq_nonneg _))

theorem exclude {w u v : P} {m k : Nat} (d : cut w u v m k) {x : ℝ} (hx : 0<x) :
    val w x < val u x ∨ val w x < val v x := by
  obtain ⟨hm,hk,a,b,c,e,f,g⟩ := d
  unfold Z at c g
  rcases le_total ((k:ℝ)*x) (m:ℝ) with h|h
  · left;apply left_cut w u m k x (by exact_mod_cast hm) hx h <;> assumption_mod_cast
  · right;apply right_cut w v m k x (by exact_mod_cast hk) h <;> assumption_mod_cast
end
end Packed
