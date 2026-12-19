import Shortcuts
import Mathlib.Analysis.SpecialFunctions.Integrals
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Shortcuts
namespace Horizon
variable {V : Type} [DecidableEq V]
structure Net (V : Type) where
  N : V → Finset V
  loop : ∀ x, x ∉ N x
  sym : ∀ {x y}, y∈N x → x∈N y
def Net.E (G : Net V) (x y : V) := y∈G.N x
variable {G : Net V} {d : V→V→ℕ} {x y : V}
theorem walk_zero {A : V→V→Prop} {m : ℕ} (w : Walk A x y m) (e : m=0) : x=y := by
  cases w with
  | nil=>rfl
  | cons _ _=>omega
theorem walk_one {A : V→V→Prop} {m : ℕ} (w : Walk A x y m) (e : m=1) : A x y := by
  cases w with
  | nil=>omega
  | cons g t=>rw [←walk_zero t (by omega)];exact g
theorem zero_iff (h : ExactMetric G.E d) : d x y=0 ↔ x=y :=
  ⟨fun e=>walk_zero (h.attain x y) e,by rintro rfl;exact h.self _⟩
theorem unit_iff (h : ExactMetric G.E d) : d x y=1 ↔ y∈G.N x := by
  constructor
  · exact fun e=>walk_one (h.attain x y) e
  · intro a
    have g:=h.step x y a y
    rw [h.self] at g
    have m : d x y≠0:=fun e=>G.loop x ((zero_iff h).mp e ▸ a)
    omega

def hit (a b x y : V) : ℕ := if (x=a ∧ y=b) ∨ (x=b ∧ y=a) then 1 else 0
def saving (d : V→V→ℕ) (a b x y : V) := d x y-relax d a b x y
def absent (G : Net V) (a b : V) := a≠b ∧ b∉G.N a
variable {a b : V}
theorem lower (h : ExactMetric G.E d) (e : absent G a b) (x y : V) :
    hit a b x y≤saving d a b x y := by
  unfold hit saving relax
  split
  · next t=>
      rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have z:=mt (zero_iff (x:=x) (y:=y) h).mp e.1
        have u:=mt (unit_iff (x:=x) (y:=y) h).mp e.2
        rw [h.self,h.self];omega
      · have z:=mt (zero_iff (x:=x) (y:=y) h).mp e.1.symm
        have u : d x y≠1:=fun f=>e.2 (G.sym ((unit_iff h).mp f))
        rw [h.self,h.self];omega
  · omega

theorem sharp (h : ExactMetric G.E d) (e : absent G a b) (diam : ∀ x y, d x y≤2) (x y : V) :
    saving d a b x y=hit a b x y := by
  apply le_antisymm _ (lower h e x y)
  have t:=diam x y
  unfold saving relax hit
  split
  · omega
  · next m=>
      have p : 0<d x a+d b y:=by
        by_contra! t'
        exact m (.inl ⟨(zero_iff h).mp (show d x a=0 by omega),((zero_iff h).mp (show d b y=0 by omega)).symm⟩)
      have q : 0<d x b+d a y:=by
        by_contra! t'
        exact m (.inr ⟨(zero_iff h).mp (show d x b=0 by omega),((zero_iff h).mp (show d a y=0 by omega)).symm⟩)
      omega

variable [Fintype V]
def gain (d : V→V→ℕ) (a b : V) := ∑ x, ∑ y, saving d a b x y
theorem two_hits (e : a≠b) : ∑ x, ∑ y, hit a b x y=2 := by
  have q (x y : V) : hit a b x y=
      (if y=b then if x=a then 1 else 0 else 0)+(if y=a then if x=b then 1 else 0 else 0) := by
    unfold hit
    by_cases i : x=a
    · subst x;simp [e]
    · by_cases j : x=b
      · subst x;simp [i]
      · simp [i,j]
  simp_rw [q]
  simp [Finset.sum_add_distrib]

theorem characterize (h : ExactMetric G.E d) :
    (∀ x y, d x y≤2) ↔ ∀ a b, absent G a b → gain d a b=2 := by
  constructor
  · intro f a b e
    unfold gain
    simp_rw [sharp h e f]
    exact two_hits e.1
  intro f a b
  by_cases u : a=b
  · subst b;rw [h.self];decide
  by_cases v : b∈G.N a
  · rw [(unit_iff h).mpr v];decide
  have e : absent G a b:=⟨u,v⟩
  have q (x y : V):=lower h e x y
  have m : ∑ x, ∑ y, hit a b x y=∑ x, ∑ y, saving d a b x y:=(two_hits u).trans (f a b e).symm
  have g:= (Finset.sum_eq_sum_iff_of_le (fun x _=>Finset.sum_le_sum (s:=Finset.univ) (fun y _=>q x y))).mp m a (Finset.mem_univ _)
  have z:=(Finset.sum_eq_sum_iff_of_le (fun y _=>q a y)).mp g b (Finset.mem_univ _)
  simp [hit,saving,relax,h.self] at z
  omega
#print axioms lower
#print axioms sharp
#print axioms characterize
end Horizon
end Shortcuts
