import Std
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
namespace Period
abbrev Block := Nat × Nat × Nat
abbrev Cover := List Block
def sep (a b : Nat) := decide (2 < a-b + (b-a) ∧ a-b + (b-a) < 19)
def valid (p : Block) := sep p.1 p.2.1 && sep p.1 p.2.2 && sep p.2.1 p.2.2
def generate : List Nat → List Nat → List Nat → List Cover
 | [], _, _ => [[]]
 | a::as, bs, cs => bs.flatMap fun b => cs.flatMap fun c =>
    if valid (a,b,c) then (generate as (bs.erase b) (cs.erase c)).map ((a,b,c) :: ·) else []
def pool := generate [3,6,9,12] [10,13,16,19] [2,5,17,20]
def repeats (x y : Block) : Bool :=
 let a := x.1 == y.1
 let b := x.2.1 == y.2.1
 let c := x.2.2 == y.2.2
 (a && b) || (a && c) || (b && c)
def conflict (p q : Cover) := p.any fun x => q.any (repeats x)
theorem count : pool.length = 30 := by decide +kernel
theorem checked : (pool.all fun p => pool.all (conflict p)) = true := by decide +kernel
theorem impossible (p q : Cover) (hp : p ∈ pool) (hq : q ∈ pool)
    (free : ∀ x ∈ p, ∀ y ∈ q, repeats x y = false) : False := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked p hp) q hq
  unfold conflict at h
  simp only [List.any_eq_true] at h
  obtain ⟨x,hx,y,hy,t⟩ := h
  rw [free x hx y hy] at t
  contradiction
#print axioms count
#print axioms impossible
end Period
