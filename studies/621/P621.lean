import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace S621
structure State where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
def start : State := ⟨3250%17,0,(3250*57)%17,0⟩
def step (h : Nat) (x : State) : State :=
  ⟨x.b,x.c,x.d,(16*x.c+h*x.b+4*x.a)%17⟩
def run (h : Nat) : Nat → State
 | 0 => start
 | n+1 => step h (run h n)
#eval (List.range 17).map fun h => (run h 34).a
theorem sieve : (List.range 17).all (fun h => decide ((run h 34).a≠1)) = true := by decide +kernel
theorem impossible (h : Nat) (hh : h<17) : (run h 34).a≠1 :=
  of_decide_eq_true (List.all_eq_true.mp sieve h (List.mem_range.mpr hh))

structure Moments (h : Nat) (t : Nat → Nat) : Prop where
  order : t 0=3
  diag : t 1=0
  edges : t 2=1
  triangle : t 3=0
  recurrence : ∀ i, t (i+4)=(16*t (i+2)+h*t (i+1)+4*t i)%17
  cyclic : t 34=t 2
theorem recover {h : Nat} {t : Nat → Nat} (m : Moments h t) (i : Nat) :
    run h i=⟨t i,t (i+1),t (i+2),t (i+3)⟩ := by
  induction i with
  | zero => simp [run,start,m.order,m.diag,m.edges,m.triangle]
  | succ i ih =>
    rw [run,ih]; simp only [step,m.recurrence i]
theorem noMoments {h : Nat} (hh : h<17) {t : Nat → Nat} (m : Moments h t) : False := by
  have b := impossible h hh
  rw [recover m] at b
  exact b (m.cyclic.trans m.edges)
theorem shift (a b c : Bool) :
    ((true ^^ a ^^ b) ^^ (true ^^ b ^^ c) ^^ (true ^^ c ^^ a)) = true := by
  cases a <;> cases b <;> cases c <;> decide
theorem cellParity (s c u v r t d f z e : Int)
    (tri : (s-c-u-v)%2=0) (latin : (c-z-r-t)%2=0)
    (sum : (e+c-s-d-f-z)%2=0) : (e-c-u-v-r-t-d-f)%2=0 := by omega
theorem obstruction (a b c x y z : Int)
    (ab : (a+x+y)%2=0) (bc : (b+y+z)%2=0)
    (ca : (c+z+x)%2=0) (odd : (a+b+c)%2=1) : False := by omega
theorem propagate (x y : Int) (s t : Int) (hs : s=1 ∨ s= -1)
    (ht : t=1 ∨ t= -1) (eq : s*y=x*t) : s*x=t*y := by
  rcases hs with h|h <;> rcases ht with g|g <;> subst s t <;> simp_all <;> omega
theorem transfer (odd even p a : Int) (size : odd+even=3080)
    (pair : p+even+a=1540) : odd-even=2*(p+a) := by omega
theorem reject {h : Nat} (hh : h<17) (p a : Int) (interface :
    p+a=0 → ∃ t, Moments h t) : p+a≠0 := by
  intro e
  obtain ⟨t,b⟩ := interface e
  exact noMoments hh b
theorem divisor : (List.range 16).all (fun k => decide
    (((k+1)^17)%17=k+1))=true := by decide +kernel
#print axioms sieve
#print axioms impossible
#print axioms recover
#print axioms noMoments
#print axioms shift
#print axioms cellParity
#print axioms obstruction
#print axioms propagate
#print axioms transfer
#print axioms reject
#print axioms divisor
end S621
