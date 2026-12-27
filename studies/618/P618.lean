import Std
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace S618
structure Branches (I S : Type) where
  go : I → S → S → Prop
  single : ∀ {i x y z}, go i x y → go i x z → y=z
  noShort : ∀ {i a b c}, go i a b → go i b c → go i c a → False
  unique : ∀ {i j x y}, go i x y → go j x y → i=j
variable {I S : Type} (f : Branches I S)
theorem adjacent (i j : I) (b c d : S) (db : f.go i d b) (bc : f.go i b c)
    (cd : f.go j c d) (db' : f.go j d b) : False := by
  have e := f.unique db db'
  subst j; exact f.noShort db bc cd

def wt (m : Nat) := ((m%2 : Nat) : Int)
def legal (m : Nat) := m<32 ∧ ∀ i : Fin 5, wt (m/2^i.val)+wt (m/2^((i.val+1)%5))≤1
def used (m : Nat) := ((List.range 5).map (fun i => wt (m/2^i))).sum
instance (m : Nat) : Decidable (legal m) := by unfold legal; infer_instance
theorem small : (List.range 32).all (fun m => decide (legal m → used m≤2)) = true := by decide +kernel
theorem fiveSlots (m : Nat) (h : legal m) : used m≤2 :=
  (of_decide_eq_true (List.all_eq_true.mp small m (List.mem_range.mpr h.1)) :
    legal m → used m≤2) h
def pack (xs : List Int) (i : Nat) := xs[i]?.getD 0
theorem half (xs ys : List Int) (eq : ys.Perm xs)
    (bound : (xs.zipWith (·+·) ys).sum≤(xs.length : Int)) :
    2*xs.sum≤(xs.length : Int) := by
  have lemma1 : ∀ (a b : List Int), a.length=b.length →
      (a.zipWith (·+·) b).sum=a.sum+b.sum := by
    intro a
    induction a with
    | nil => intro b h; cases b <;> simp_all
    | cons i is ih =>
      intro b h
      cases b with
      | nil => simp at h
      | cons j js =>
        simp at h
        simp [ih js h]; omega
  have es : ∀ a b : List Int, a.Perm b → a.sum=b.sum := by
    intro a b h
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp; omega
    | trans _ _ u v => omega
  have e := es ys xs eq
  rw [lemma1 _ _ eq.length_eq.symm] at bound
  omega
theorem cell (t s q r z : Int) (ht : 0≤t) (hr : r=54-2*t-3*s)
    (hk : r=0 ∨ 4≤r) (hz : 0≤z) (le : 2*z≤r)
    (short : r=4 → z=0) (hq : q=t*(t-1)/2) :
    z≤2*(r+4*q-4*t) ∧
    (z=2*(r+4*q-4*t) → z=0 ∨ (t=2 ∧ s=15 ∧ r=5 ∧ z=2)) := by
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
structure Input (p a c H R F Z : Int) : Prop where
  b : 15*(c-16*N-20*p) ≤ F
  l : Z≤2*(U a+9*c-3*W p+4*H)
  h : F≤2*R-U a+Z
  cap : c≤17*N+10*p
  d : U a≤2*R
variable {p a c H R F Z : Int} (h : Input p a c H R F Z)
include h
theorem slacks :
    let x := F-15*(c-16*N-20*p)
    let y := 2*(U a+9*c-3*W p+4*H)-Z
    let z := 2*R-U a+Z-F
    let k := 17*N+10*p-c
    0≤x ∧ 0≤y ∧ 0≤z ∧ 0≤k ∧
    2*R+U a+8*H+690*p-68183115000=x+y+z+3*k := by
  cases h; simp only [N,W,T] at *; omega
theorem joint : 2*R+U a+8*H+690*p≥68183115000 := by
  have := slacks h; omega
theorem projection : 2*R+4*H+345*p≥34091557500 := by
  have := joint h; have := h.d; omega
theorem positive (e : R+2*H≤17045778749) : p≥1 := by
  have := projection h; omega
theorem tied (hp : p=0) (e : R+2*H=17045778750) :
    2*R=U a ∧ c=1616615000 ∧ Z=1426425000 ∧ F=1426425000 ∧
    U a+9*c-3*W p+4*H=713212500 := by
  have v := slacks h; have := h.d; simp only [N,W,T] at *; omega
theorem edge (hp : p=0) (hr : R=4754750004) : 6145514373≤H := by
  have := projection h; omega
#print axioms adjacent
#print axioms small
#print axioms fiveSlots
#print axioms half
#print axioms cell
#print axioms slacks
#print axioms joint
#print axioms projection
#print axioms positive
#print axioms tied
#print axioms edge
omit h in
theorem oddGrid (m : Int) : 55*5≠2*m := by omega
theorem strict (hp : p=0)
    (rows : (2*R=U a ∧ c=1616615000 ∧ Z=1426425000 ∧ F=1426425000 ∧
      U a+9*c-3*W p+4*H=713212500) → ∃ m : Int, 55*5=2*m) :
    17045778751≤R+2*H := by
  have v := projection h
  by_cases e : R+2*H=17045778750
  · obtain ⟨m,q⟩ := rows (tied h hp e)
    exact False.elim (oddGrid m q)
  · omega
#print axioms oddGrid
#print axioms strict
end S618
