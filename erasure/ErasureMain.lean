import DetoursMain
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ} {x y z a b : V}
def subgraph (H G : Net V) := ∀ x, H.N x ⊆ G.N x
def live (G : Net V) (F : Finset (V×V)) : Net V where
  N x:=(G.N x).filter fun y=>(x,y)∉F ∧ (y,x)∉F
  loop x:=by simp [G.loop]
  sym:=by
    intro x y g
    obtain ⟨e,i,j⟩:=mem_filter.mp g
    exact mem_filter.mpr ⟨G.sym e,j,i⟩

theorem live_sub (G : Net V) (F : Finset (V×V)) : subgraph (live G F) G:=
  fun _ _ t=>(mem_filter.mp t).1
theorem live_iff (G : Net V) (F : Finset (V×V)) (x y : V) :
    y∈(live G F).N x ↔ damaged G F x y:=by simp [live,damaged]
variable {H : Net V}
theorem Moore.cap (h : Moore G k) (u : subgraph H G) (x : V) : (H.N x).card≤k:=
  (card_le_card (u x)).trans_eq (h.deg x)
theorem Moore.thin (h : Moore G k) (u : subgraph H G) (e : x≠y) : routes H x y≤1:=by
  rw [←h.unique x y e,routes,routes]
  apply Nat.add_le_add
  · by_cases t : y∈H.N x
    · simp [t,u x t]
    · simp [t]
  · exact card_le_card (fun _ t=>mem_inter.mpr ⟨u x (mem_inter.mp t).1,u y (mem_inter.mp t).2⟩)

variable [Fintype V]
def lost (H : Net V) := ∑ x,missing H x
def deficit (H : Net V) (k : ℕ) (x : V) := k-(H.N x).card
def mass (H : Net V) (k : ℕ) := ∑ x,deficit H k x
def energy (H : Net V) (k : ℕ) := ∑ x,(deficit H k x)^2

theorem Moore.local_loss (h : Moore G k) (u : subgraph H G) (x : V) :
    missing H x+(∑ y∈H.N x,(H.N y).card)=k^2:=by
  rw [←row H]
  unfold missing
  rw [←sum_add_distrib]
  calc
    _ = ∑ z∈others x,routes G x z:=by
      apply sum_congr rfl
      intro z t
      have g:= (mem_erase.mp t).1.symm
      rw [h.unique _ _ g]
      exact Nat.sub_add_cancel (h.thin u g)
    _ = k^2:=by rw [row];simp [h.deg,pow_two]

theorem exchange (H : Net V) (f : V→ℕ) :
    ∑ x,∑ y∈H.N x,f y=∑ y,(H.N y).card * f y:=by
  have t (x : V) : ∑ y∈H.N x,f y=∑ y : V,if x∈H.N y then f y else 0:=by
    have g (y : V) : x∈H.N y ↔ y∈H.N x:=⟨fun p=>H.sym p,fun p=>H.sym p⟩
    simp_rw [g]
    rw [sum_ite_mem];simp
  simp_rw [t]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [←sum_filter]
  simp

theorem Moore.reach_loss (h : Moore G k) (u : subgraph H G) :
    lost H+energy H k=2*k*mass H k:=by
  have a:=sum_congr (s₁:=univ) rfl (fun x _=>h.local_loss u x)
  rw [sum_add_distrib,exchange H (fun y=>(H.N y).card)] at a
  have t (x : V) : k^2+(deficit H k x)^2=
      (H.N x).card*(H.N x).card+2*k*deficit H k x:=by
    have j : k=(H.N x).card+deficit H k x:=(Nat.add_sub_of_le (h.cap u x)).symm
    nlinarith only [congrArg (fun a : ℕ=>a^2) j,congrArg (fun a : ℕ=>2*a*deficit H k x) j]
  have b:=sum_congr (s₁:=univ) rfl (fun x _=>t x)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at b
  unfold lost energy mass
  omega
#print axioms Moore.thin
#print axioms Moore.local_loss
#print axioms exchange
#print axioms Moore.reach_loss
end Shortcuts.Horizon
