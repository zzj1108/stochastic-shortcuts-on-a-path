import Std
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace S615
def T : Int := 266266000
def N : Int := 95095000
def U (a : Int) := 9*(360*T-a)
def W (p : Int) := 60*(T-p)
def t (i : Nat) : Int := ↑(i/19)
def s (i : Nat) : Int := ↑(i%19)
def r (i : Nat) := 54-2*t i-3*s i
def q (i : Nat) := (t i*(t i-1))/2
def slack (i : Nat) := r i+4*q i-4*t i
def OK (i : Nat) := r i=0 ∨ 4≤r i
def one (i : Nat) : Int := if t i=1 then 1 else 0
def three (i : Nat) : Int := if t i=3 then 1 else 0
def law (i : Nat) := OK i → 0≤slack i ∧
    (slack i=0 ↔ (t i=0 ∧ s i=18) ∨ (t i=1 ∧ s i=16) ∨ (t i=3 ∧ s i=16)) ∧
    (slack i=0 → q i=3*three i ∧ t i=one i+3*three i) ∧
    (slack i=1 ↔ t i=2 ∧ s i=15) ∧ 0≤q i
instance (i : Nat) : Decidable (law i) := by unfold law OK; infer_instance
theorem test : (List.range 532).all (fun i => decide (law i)) = true := by decide +kernel
theorem row (i : Nat) (h : i<532) : law i :=
  of_decide_eq_true (List.all_eq_true.mp test i (List.mem_range.mpr h))
def valid (xs : List Nat) := ∀ i ∈ xs, i<532 ∧ OK i
def tot (xs : List Nat) (f : Nat → Int) := (xs.map f).sum
theorem sumLaw (xs : List Nat) (h : valid xs) :
    0≤tot xs slack ∧ 0≤tot xs q ∧
    tot xs slack = 54*xs.length - 6*tot xs t - 3*tot xs s + 4*tot xs q ∧
    (tot xs slack=0 → tot xs q=3*tot xs three ∧ tot xs t=tot xs one+3*tot xs three) := by
  induction xs with
  | nil => simp [tot]
  | cons i xs ih =>
    have u := h i (by simp)
    have v := row i u.1 u.2
    have w := ih (fun i hi => h i (by simp [hi]))
    have e : slack i = 54-6*t i-3*s i+4*q i := by unfold slack r; omega
    simp only [tot,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ] at w ⊢
    omega
theorem rigidity (xs : List Nat) (h : valid xs) (he : tot xs slack=0) :
    ∀ i ∈ xs, slack i=0 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have a := h i (by simp)
    have u := (row i a.1 a.2).1
    have k : valid xs := fun i hi => h i (by simp [hi])
    have v := (sumLaw xs k).1
    have e : slack i+tot xs slack=0 := by simpa [tot] using he
    intro j hj
    rcases List.mem_cons.mp hj with hj|hj
    · subst j; omega
    · exact ih k (by omega) j hj
structure Grid (p a c H : Int) where
  xs : List Nat
  admissible : valid xs
  count : (xs.length : Int)=60*T
  trans : tot xs t = 30*(T-p)
  tri : tot xs s=3*(a-c)
  pairs : tot xs q=H
  cap : c≤17*N+10*p
  volume : 9*c≤W p
variable {p a c H : Int} (g : Grid p a c H)
include g
theorem identity : tot g.xs slack = U a+9*c-3*W p+4*H ∧ 0≤tot g.xs slack := by
  have := sumLaw _ g.admissible; have := g.count; have := g.trans; have := g.tri
  have := g.pairs; unfold U W; omega
theorem lowerBounds : 270*p≥180*T-153*N-U a-4*H ∧ 120*p≥120*T-U a-4*H := by
  have u := identity g; have := g.cap; have e := g.volume; unfold W at u e
  omega
theorem zero (hp : p=0) : U a+4*H≥33378345000 := by
  have b := lowerBounds g; unfold N T at b; omega
theorem edge (hp : p=0) (ha : a=94799148888) : 5967211248≤H := by
  have b := zero g hp; simp only [U,T] at b; omega
theorem equality (hp : p=0) (ha : a=94799148888) (hh : H=5967211248) :
    c=1616615000 ∧ tot g.xs slack=0 ∧ tot g.xs one=2020768752 ∧
    tot g.xs three=1989070416 ∧ ∀ i ∈ g.xs, slack i=0 := by
  have u := identity g; have b := g.cap
  simp only [W,U,T,N] at u b
  have z : tot g.xs slack=0 := by omega
  have v := (sumLaw _ g.admissible).2.2.2 z
  have := g.pairs; have e := g.trans; unfold T at e
  exact ⟨by omega,z,by omega,by omega,rigidity _ g.admissible z⟩
omit g in
theorem isolatedWitness : 54*15975960000 - 6*7987980000 -
    3*(3*(94799148888-(1616615000:Int))) + 4*5967211248=0 := by decide
#print axioms test
#print axioms row
#print axioms sumLaw
#print axioms rigidity
#print axioms identity
#print axioms lowerBounds
#print axioms zero
#print axioms edge
#print axioms equality
#print axioms isolatedWitness
end S615
