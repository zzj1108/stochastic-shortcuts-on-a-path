import Order26
import Span
import Lower
import Example
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

open Fractions

theorem games_allowed {H : ℕ} {v : Profile} (a : symmetricGame H v) :
    Profile.allowed H v := by
  obtain ⟨i,j,k,hi,hj,hk,rfl⟩ := a
  simp only [Profile.allowed];omega

theorem scale (N : ℕ) (h : 2≤N) :
    ∃ m, 72*N^2 ≤ 288*(m+1) ∧ ∃ s : Chain N m,
      (∀ v, s.field v → Profile.allowed (72*N^2) v) ∧
      Returns s.field s.home s.x s.y m ∧ Changes s.field s.winner s.time (2*m) := by
  obtain ⟨m,d,s,v,k,w⟩ := many N h
  exact ⟨m,by omega,s,fun _ e=>games_allowed (v _ e),k,w⟩

theorem path_bounds {n : ℕ} (hn : 4≤n)
    {j m : ℕ} {v : Profile} {x y t : ℕ → ℝ} {w : ℕ → Profile}
    (a : Changes (Path.feasible n) w t j) (b : Returns (Path.feasible n) v x y m) :
    j ≤ 9*Path.capacity n ∧ m < 3*Path.capacity n ∧
    (m:ℝ) ≤ ((v.poly.a:ℝ)+2*Path.capacity n)*(x m-x 0) :=
  ⟨Path.switches a,Path.returns hn b,return_budget Path.valid b⟩

theorem reversals_at_every_order {n : ℕ} (h : 18<n) :
    ∃ v w u : Profile, Path.feasible n v ∧ Path.feasible n w ∧ Path.feasible n u ∧
    Flips v w ∧ ∀ p : ℝ, 0<p → p<1 → v.gain p<u.gain p ∧ w.gain p<u.gain p := by
  have hn : n=Tail.size 0 (n-18) := by unfold Tail.size;omega
  obtain ⟨q,v,d,g⟩ := Tail.separation 0 (n-18) (by omega)
  rw [hn]
  exact ⟨_,_,v,Tail.realA _ _,Tail.realB _ _,d,q,g⟩

#print axioms reversals_at_every_order
#print axioms scale
#print axioms path_bounds
end Reentry
