import ResponseMain
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ} {x y z a b : V}
def routes (G : Net V) (x z : V) :=
  (if z∈G.N x then 1 else 0)+(G.N x ∩ G.N z).card
def covers (G : Net V) := ∀ x z, x≠z → 1≤routes G x z
structure Moore (G : Net V) (k : ℕ) : Prop where
  deg : ∀ x, (G.N x).card=k
  unique : ∀ x z, x≠z → routes G x z=1
variable [Fintype V]
def others (x : V) := univ.erase x
def missing (G : Net V) (x : V) := ∑ z ∈ others x, (1-routes G x z)
def overlap (G : Net V) (x : V) := ∑ z ∈ others x, (routes G x z-1)
def slack (G : Net V) (k : ℕ) (x : V) :=
  k*(k-(G.N x).card)+∑ y∈G.N x, (k-(G.N y).card)

theorem row (G : Net V) (x : V) :
    ∑ z∈others x, routes G x z = ∑ y∈G.N x, (G.N y).card := by
  have eq (z : V) : (G.N x ∩ G.N z).card=∑ y∈G.N x, if z∈G.N y then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    congr 1
    ext y
    simp only [mem_filter,mem_inter]
    exact and_congr_right fun _=>⟨fun h=>G.sym h,fun h=>G.sym h⟩
  have g (s : Finset V) : ∑ z : V, (if z∈s then 1 else 0 : ℕ)=s.card:=by simp
  have m : ∑ z, routes G x z=(G.N x).card+∑ y∈G.N x, (G.N y).card:=by
    simp_rw [routes,eq]
    rw [sum_add_distrib,g,sum_comm]
    simp_rw [g]
  rw [←sum_erase_add _ _ (mem_univ x),show routes G x x=(G.N x).card by simp [routes,G.loop]] at m
  unfold others
  omega

theorem balance (cap : ∀ y,(G.N y).card≤k) (x : V) :
    k^2+1+missing G x=Fintype.card V+slack G k x+overlap G x:=by
  have m : (∑ z∈others x,routes G x z)+missing G x=(others x).card+overlap G x:=by
    have e : (others x).card=∑ _z∈others x,(1:ℕ):=by simp
    unfold missing overlap
    rw [e,←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun _ _=>by omega)
  rw [row] at m
  have p : (∑ y∈G.N x,(G.N y).card)+(∑ y∈G.N x,(k-(G.N y).card))=(G.N x).card*k:=by
    rw [←sum_add_distrib]
    calc
      _ = ∑ _y∈G.N x,k:=sum_congr rfl (fun y _=>by have:=cap y;omega)
      _ = _:=by simp
  have g : (others x).card+1=Fintype.card V:=by
    simpa [others] using card_erase_add_one (mem_univ x)
  have f : k*(k-(G.N x).card)+(G.N x).card*k=k^2:=by
    rw [mul_comm (G.N x).card,←mul_add,Nat.sub_add_cancel (cap x),pow_two]
  unfold slack
  omega

theorem saturation (cap : ∀ y,(G.N y).card≤k) (big : Fintype.card V=k^2+1)
    (pos : 0<k) (cv : covers G) : Moore G k := by
  have zero (x : V) : slack G k x=0 ∧ overlap G x=0:=by
    have m : missing G x=0:=by
      apply sum_eq_zero
      intro z hz
      have:=cv x z (mem_erase.mp hz).1.symm
      omega
    have t:=balance cap x
    omega
  constructor
  · intro x
    have t:=(zero x).1
    unfold slack at t
    have f:=(mul_eq_zero.mp (show k*(k-(G.N x).card)=0 by omega)).resolve_left pos.ne'
    have:=cap x
    omega
  · intro x z e
    have a:=cv x z e
    have b : routes G x z-1≤overlap G x:=
      single_le_sum (f:=fun j=>routes G x j-1) (fun _ _=>Nat.zero_le _) (show z∈others x by simp [others,e.symm])
    have:=(zero x).2
    omega

omit [Fintype V] in
theorem cover_of_small {d : V→V→ℕ} (h : ExactMetric G.E d) (small : ∀ x y,d x y≤2) : covers G := by
  intro x y e
  unfold routes
  by_cases t : y∈G.N x
  · simp [t]
  have m:=h.attain x y
  have a:=small x y
  have z:=mt (zero_iff (x:=x) (y:=y) h).mp e
  have g:=mt (unit_iff (x:=x) (y:=y) h).mp t
  have b : d x y=2:=by omega
  have f {r : ℕ} (w : Walk G.E x y r) (v : r=2) : (G.N x ∩ G.N y).Nonempty:=by
    cases w with
    | nil=>omega
    | cons u w=>exact ⟨_,mem_inter.mpr ⟨u,G.sym (walk_one w (by omega))⟩⟩
  have j:=card_pos.mpr (f m b)
  omega
theorem test57 {d : V→V→ℕ} (h : ExactMetric G.E d) (cap : ∀ x,(G.N x).card≤57)
    (size : Fintype.card V=3250) (t : ∀ a b,absent G a b → gain d a b=2) : Moore G 57 :=
  saturation cap size (by decide) (cover_of_small h ((characterize h).mpr t))
#print axioms test57
#print axioms row
#print axioms balance
#print axioms saturation
#print axioms cover_of_small
end Shortcuts.Horizon
