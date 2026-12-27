import Std
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace S616
variable {α β : Type} [DecidableEq β]
def miss (f g : α → β) (xs : List α) :=
  xs.filter (fun x => decide (f x ≠ g x))
def Align (f g : α → β) (xs : List α) :=
  (∀ x ∈ xs, ∃ y ∈ xs, f x = g y) ∧
  (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x=y)
theorem second {f g : α → β} {xs : List α} (h : Align f g xs)
    {x : α} (hx : x ∈ xs) (b : f x ≠ g x) :
    ∃ y ∈ miss f g xs, x ≠ y ∧ f x = g y := by
  obtain ⟨y,hy,e⟩ := h.1 x hx
  have d : x ≠ y := by intro k; subst y; contradiction
  have p : f y ≠ g y := fun a => d (h.2 x hx y hy (e.trans a.symm))
  exact ⟨y,by simp [miss,hy,p],d,e⟩
theorem noSingle {f g : α → β} {xs : List α} (h : Align f g xs) :
    (miss f g xs).length ≠ 1 := by
  intro m
  obtain ⟨x,e⟩ := List.length_eq_one_iff.mp m
  have a : x ∈ miss f g xs := by simp [e]
  have p := List.mem_filter.mp a
  obtain ⟨y,hy,k,_⟩ := second h p.1 (of_decide_eq_true p.2)
  simp [e] at hy
  exact k hy.symm
theorem sizeBound (f g : α → β) (xs : List α) (n : xs.length = 54) :
    (miss f g xs).length ≤ 54 := by
  rw [← n]
  exact List.length_filter_le _ _
def q (d : Nat) : Int := (d:Int)*(d-1 : Int)/2
def flag (d : Nat) : Int := if d=0 then 0 else 1
def more (d : Nat) : Int := if 3≤d then 1 else 0
def lead (d : Nat) : Int := ↑d
def good (d : Nat) := d≤54 ∧ d≠1
def law (d : Nat) := d≠1 →
    2*flag d≤lead d ∧ lead d≤54*flag d ∧
    3*more d ≤ 2*q d-lead d ∧ 2*q d≤53*lead d ∧
    3*lead d-4*flag d≤2*q d ∧ lead d-2*flag d≤52*more d ∧
    (2*q d=lead d ↔ d=0 ∨ d=2)
instance (d : Nat) : Decidable (law d) := by unfold law; infer_instance
theorem kernel : (List.range 55).all (fun d => decide (law d)) = true := by decide +kernel
theorem row (d : Nat) (h : good d) : law d :=
  of_decide_eq_true (List.all_eq_true.mp kernel d (List.mem_range.mpr (by unfold good at h; omega)))
def tot (xs : List Nat) (f : Nat → Int) := (xs.map f).sum
def clean (xs : List Nat) := ∀ d ∈ xs, good d
theorem aggregate (xs : List Nat) (h : clean xs) :
    2*tot xs flag≤tot xs lead ∧ tot xs lead≤54*tot xs flag ∧
    3*tot xs more≤2*tot xs q-tot xs lead ∧ 2*tot xs q≤53*tot xs lead ∧
    3*tot xs lead-4*tot xs flag≤2*tot xs q ∧
    tot xs lead-2*tot xs flag≤52*tot xs more := by
  induction xs with
  | nil => simp [tot]
  | cons d xs ih =>
    have a := h d (by simp)
    have r := row d a a.2
    have v := ih (fun x hx => h x (by simp [hx]))
    simp only [tot,List.map_cons,List.sum_cons] at v ⊢
    omega
theorem exactMin (xs : List Nat) (h : clean xs) :
    2*tot xs q=tot xs lead ↔ ∀ d ∈ xs, d=0 ∨ d=2 := by
  induction xs with
  | nil => simp [tot]
  | cons d xs ih =>
    have a := h d (by simp)
    have r := row d a a.2
    have v : clean xs := fun x hx => h x (by simp [hx])
    have t := aggregate xs v
    have e := ih v
    have m : ∀ zs : List Nat, 0 ≤ tot zs more := by
      intro zs
      induction zs with
      | nil => simp [tot]
      | cons i is hi =>
        simp only [tot,List.map_cons,List.sum_cons,more] at hi ⊢
        split <;> omega
    have w := m xs
    have p : 0≤more d := by unfold more; split <;> omega
    simp only [tot,List.map_cons,List.sum_cons] at e t w ⊢
    have f := r.2.2.2.2.2.2
    rw [List.forall_mem_cons, ← e, ← f]
    omega
def T : Int := 266266000
def N : Int := 95095000
def U (a : Int) := 9*(360*T-a)
structure Census (p a j : Int) where
  xs : List Nat
  valid : clean xs
  mass : tot xs lead = U a
  cap : 100*p ≥ 60*T-68*N-U a+2*j
  empty : 0≤j
variable {p a j : Int} (c : Census p a j)
include c
theorem bounds :
    100*p+2*tot c.xs q ≥ 9509500000+2*j+3*tot c.xs more ∧
    100*p+54*tot c.xs flag ≥ 9509500000+2*j ∧
    100*p+2*tot c.xs flag+52*tot c.xs more ≥ 9509500000+2*j := by
  have u := c.cap; unfold T N at u
  have := aggregate _ c.valid; have := c.mass; omega
theorem force (hh : tot c.xs q ≤ 4754750003) : 1 ≤ p := by
  have h : 0≤tot c.xs more := by
    generalize c.xs=zs
    induction zs with
    | nil => simp [tot]
    | cons i is hi =>
      simp only [tot,List.map_cons,List.sum_cons,more] at hi ⊢
      split <;> omega
  have := aggregate _ c.valid; have := c.empty; have := c.mass; have := c.cap
  simp only [U,N,T] at *
  omega
theorem endpoint (ha : a=94799148888) :
    4754750004≤tot c.xs q ∧ 176101852≤tot c.xs flag ∧ tot c.xs flag≤4754750004 := by
  have v := aggregate _ c.valid; have b := c.mass
  have k : 0≤tot c.xs more := by
    generalize c.xs=zs
    induction zs with
    | nil => simp [tot]
    | cons i is hi =>
      simp only [tot,List.map_cons,List.sum_cons,more] at hi ⊢
      split <;> omega
  simp only [U,T,ha] at b
  omega
#print axioms second
#print axioms noSingle
#print axioms sizeBound
#print axioms kernel
#print axioms row
#print axioms aggregate
#print axioms exactMin
#print axioms bounds
#print axioms force
#print axioms endpoint
end S616
