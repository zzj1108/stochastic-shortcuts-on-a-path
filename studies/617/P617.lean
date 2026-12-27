import Std
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace S617
-- At arc bc the ordered pair stores predecessor and successor symbols.
structure Turn (α : Type) where
  Bad : α → α → α → Prop
  At : α → α → α → α → Prop
  rotate : ∀ {a b c}, Bad a b c → Bad b c a
  inBad : ∀ {a b c d}, At a b c d → Bad a b c
  outBad : ∀ {a b c d}, At a b c d → Bad b c d
  noClose : ∀ {a b c d}, At a b c d → a≠d
  next : ∀ {a b c}, Bad a b c → ∃ d, At a b c d
  prev : ∀ {b c d}, Bad b c d → ∃ a, At a b c d
  atMost : α → α → Prop
  bound : ∀ {a b c d e}, atMost b c → Bad b c a → Bad b c d → Bad b c e →
    a=d ∨ a=e ∨ d=e
variable {α : Type} (M : Turn α) {a b c d e : α}
theorem turnBack (low : M.atMost b c) (x : M.At a b c d) :
    M.At d b c a := by
  have p := M.rotate (M.inBad x)
  have q := M.outBad x
  obtain ⟨z,h⟩ := M.next (M.rotate (M.rotate q))
  rcases M.bound low p q (M.outBad h) with f|f|f
  · exact False.elim (M.noClose x f)
  · rw [f]; exact h
  · exact False.elim (M.noClose h f)
def Four (d b c a : α) :=
  M.At d b c a ∧ M.At b c a d ∧ M.At c a d b ∧ M.At a d b c
theorem overload (q : Four M d b c a) (rear : M.Bad d e a)
    (bc : b≠c) (be : b≠e) (ce : c≠e) : ¬M.atMost a d := by
  intro low
  have p := M.outBad q.2.2.1
  have r := M.rotate (M.inBad q.2.2.1)
  have s := M.rotate (M.rotate rear)
  exact (M.bound low p r s).elim bc (fun f => f.elim be ce)
theorem pentagon (x : M.At a b c d) (rear : M.Bad d e a)
    (bc : b≠c) (be : b≠e) (ce : c≠e) :
    ¬M.atMost b c ∨ ¬M.atMost a d ∨ (M.At d b c a ∧ ¬Four M d b c a) := by
  by_cases h : M.atMost b c
  · by_cases k : M.atMost a d
    · exact Or.inr (Or.inr ⟨turnBack M h x,fun f => overload M f rear bc be ce k⟩)
    · exact Or.inr (Or.inl k)
  · exact Or.inl h

def cost (m : Int) := m*(m-2)
theorem charge (m : Int) (hm : 3≤m) : m≤cost m := by
  have t := Int.mul_nonneg (show 0≤m by omega) (show 0≤m-3 by omega)
  rw [Int.mul_sub,Int.mul_comm m 3] at t
  unfold cost; rw [Int.mul_sub,Int.mul_comm m 2]; omega
theorem branch (t s f : Int) (ht : 0≤t) (_hs : 0≤s) (hf : 0≤f)
    (h : 2*t+3*s+5*f≤56) (hr : 56-2*t-3*s-5*f=0 ∨ 4≤56-2*t-3*s-5*f)
    (gap5 : 56-2*t-3*s-5*f≠5) : 5*(s-16-2*t)≤5*f := by omega
theorem cell (t s q r l : Int) (ht : 0≤t) (_hs : 0≤s)
    (hr : r=54-2*t-3*s) (hk : r=0 ∨ 4≤r)
    (hl : l=0 ∨ 5≤l) (le : l≤r)
    (hq : q=t*(t-1)/2) : l≤5*(r+4*q-4*t) := by
  by_cases h : 3≤t
  · have p := Int.mul_nonneg (show 0≤t by omega) (show 0≤t-3 by omega)
    rw [Int.mul_sub,Int.mul_comm t 3] at p
    rw [Int.mul_sub,Int.mul_one] at hq
    omega
  have a : t=0 ∨ t=1 ∨ t=2 := by omega
  rcases a with h|h|h <;> subst t <;> omega
def N : Int := 95095000
def T : Int := 266266000
def U (a : Int) := 9*(360*T-a)
def W (p : Int) := 60*(T-p)
structure Input (p a c H R F L : Int) : Prop where
  branchMass : 15*(c-16*N-20*p) ≤ F
  cellMass : L≤5*(U a+9*c-3*W p+4*H)
  load : F≤2*R-U a+L
  cap : c≤17*N+10*p
  mismatch : U a≤2*R
variable {p a c H R F L : Int} (h : Input p a c H R F L)
include h
theorem joint : 2*R+20*H+4*U a+1500*p ≥ 168318150000 := by
  cases h; simp only [N,W,T] at *; omega
theorem projection : R+2*H+150*p ≥ 16831815000 := by
  have := joint h; have := h.mismatch; omega
theorem positive (x : R+2*H≤16831814999) : 1≤p := by
  have := projection h; omega
theorem corner (hp : p=0) (ha : a=94799148888) (hh : H=5967211248) :
    5467962504≤R := by
  have b := joint h; simp only [U,T] at b; omega
theorem reverse (hp : p=0) (hr : R=4754750004) : 6038532498≤H := by
  have := projection h; omega
#print axioms turnBack
#print axioms overload
#print axioms pentagon
#print axioms charge
#print axioms branch
#print axioms cell
#print axioms joint
#print axioms projection
#print axioms positive
#print axioms corner
#print axioms reverse
end S617
