import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace S620

def bit (m j : Nat) : Nat := (m/2^(j%5))%2
def oddWord (m : Nat) := (List.range 5).any fun i => bit m i == bit m (i+1)
theorem oddCheck : (List.range 32).all oddWord=true := by decide +kernel
theorem breakPair (m : Nat) (h : m<32) :
    ∃ i : Nat, i<5 ∧ bit m i=bit m (i+1) := by
  have w := List.all_eq_true.mp oddCheck m (List.mem_range.mpr h)
  simpa [oddWord,List.any_eq_true] using w
theorem oddCycle {α : Type} (a b c d e : α)
    (flip : α → α) (i : ∀ x, flip (flip x)=x) (nf : ∀ x, flip x ≠ x)
    (ab : flip a=b) (bc : flip b=c) (cd : flip c=d) (de : flip d=e)
    (ea : flip e=a) : False := by
  subst b c d e
  simp only [i] at ea
  exact nf a ea
def independent (m : Nat) :=
  (List.range 5).all fun j => decide (bit m j+bit m (j+1)≤1)
def remote (m : Nat) :=
  (List.range 5).all fun j => decide (bit m (j+2)+bit m (j+3)≤1)
theorem uniqueCheck :
    (List.range 32).all (fun m => !independent m || remote m) = true := by decide +kernel
theorem uniqueAway (m i : Nat) (hm : m<32) (hi : i<5) (h : independent m=true) :
    bit m (i+2)+bit m (i+3)≤1 := by
  have w := List.all_eq_true.mp uniqueCheck m (List.mem_range.mpr hm)
  have t : remote m=true := by simpa [h] using w
  exact of_decide_eq_true (List.all_eq_true.mp t i (List.mem_range.mpr hi))
-- Injections into finite lists. Domain lists need no ordering.
theorem injectCount {A B : Type} (xs : List A) (ys : List B) (f : A → B)
    (nd : xs.Nodup) (inside : ∀ x ∈ xs, f x ∈ ys)
    (unique : ∀ x ∈ xs, ∀ y ∈ xs, f x=f y → x=y) : xs.length≤ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have a := inside x (by simp)
    obtain ⟨l,r,e⟩ := List.append_of_mem a
    have b := List.nodup_cons.mp nd
    have c : ∀ z ∈ xs, f z ∈ l++r := by
      intro z hz
      have u := inside z (by simp [hz])
      have w : f z≠f x := by
        intro q
        have eq := unique z (by simp [hz]) x (by simp) q
        subst z; exact b.1 hz
      rw [e] at u
      simpa [w] using u
    have d := ih (l++r) b.2 c
      (fun z hz v hv => unique z (by simp [hz]) v (by simp [hv]))
    rw [e]; simp only [List.length_append,List.length_cons] at d ⊢; omega

theorem vCost (t s r q f l : Int) (ht : 0≤t)
    (hr : r=54-2*t-3*s) (hq : q=t*(t-1)/2)
    (ok : r=0 ∨ 4≤r) (hf : 0≤f) (hl : 0≤l)
    (len : 5*f+2*l≤r) (small : r≤5 → l=0) :
    f+l≤r+4*q-4*t := by
  by_cases h : 3≤t
  · have k := Int.mul_nonneg (show 0≤t by omega) (show 0≤t-3 by omega)
    rw [Int.mul_sub,Int.mul_comm t 3] at k
    rw [Int.mul_sub,Int.mul_one] at hq
    omega
  have a : t=0 ∨ t=1 ∨ t=2 := by omega
  rcases a with h|h|h <;> subst t <;> omega
theorem yCost (v f l z single : Int) (a : f+l≤v)
    (b : z-l+single≤2*f) : l+single≤2*v-z := by omega
theorem heavy (m : Int) (h : 3≤m) : m≤m*(m-2) := by
  have k := Int.mul_nonneg (show 0≤m by omega) (show 0≤m-3 by omega)
  rw [Int.mul_sub,Int.mul_comm m 3] at k
  rw [Int.mul_sub,Int.mul_comm m 2]; omega

structure Ledger where
  b : Int
  V : Int
  K : Int
  Z : Int
  rho : Int
  D : Int
  long : Int
  single : Int
  first : Int
  second : Int
  third : Int
  fourth : Int
  fifth : Int
  partition : b=first+second+third+fourth+fifth
  marks : 5*b=rho+Z
  overload : rho+D≤K
  cell : long+single≤2*V-Z
  i1 : first≤rho
  i2 : second≤long
  i3 : third≤D
  i4 : fourth≤single
  i5 : fifth≤D
  sides : 2*third+fifth≤2*D
  nonneg : 0≤D

def unspent (a : Ledger) :=
   2*(a.K-a.rho-a.D) + (2*a.V-a.Z-a.long-a.single) +
   (a.rho-a.first) + (a.long-a.second) + (a.D-a.third) +
   (a.single-a.fourth) + (a.D-a.fifth)
theorem accounting (a : Ledger) :
    unspent a = 2*(a.V+a.K-3*a.b) ∧ 0≤unspent a := by
  unfold unspent
  have := a.partition; have := a.marks; have := a.overload; have := a.cell
  have := a.i1; have := a.i2; have := a.i3; have := a.i4; have := a.i5
  omega
theorem localBound (a : Ledger) : 3*a.b ≤ a.V+a.K := by
  have := accounting a; omega
theorem rigid (a : Ledger) (e : 3*a.b=a.V+a.K) :
    a.K=a.rho+a.D ∧ a.long+a.single=2*a.V-a.Z ∧ a.first=a.rho ∧
    a.second=a.long ∧ a.third=a.D ∧ a.fourth=a.single ∧ a.fifth=a.D := by
  have h := accounting a; unfold unspent at h
  have := a.overload; have := a.cell; have := a.i1; have := a.i2
  have := a.i3; have := a.i4; have := a.i5; omega
theorem sideLoss (a : Ledger) : a.D≤4*(a.V+a.K-3*a.b) := by
  have h := accounting a; unfold unspent at h
  have := a.overload; have := a.cell; have := a.i1; have := a.i2
  have := a.i3; have := a.i4; have := a.i5; have := a.sides; omega
theorem noHeavyFive (a : Ledger) (h : 3*a.b=a.V+a.K) : a.D=0 := by
  have := sideLoss a; have := a.nonneg; omega
def tot (xs : List Ledger) (f : Ledger → Int) := (xs.map f).sum
theorem many (xs : List Ledger) : 3*tot xs Ledger.b≤tot xs Ledger.V+tot xs Ledger.K := by
  induction xs with
  | nil => simp [tot]
  | cons a xs ih =>
    have := localBound a
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega
theorem sideSum (xs : List Ledger) :
    tot xs Ledger.D ≤ 4*(tot xs Ledger.V+tot xs Ledger.K-3*tot xs Ledger.b) := by
  induction xs with
  | nil => simp [tot]
  | cons a xs ih =>
    have := sideLoss a
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    omega
def T : Int := 266266000
def N : Int := 95095000
structure Census (p c H R U : Int) where
  xs : List Ledger
  branch : 3*(c-16*N-20*p) ≤ tot xs Ledger.b
  cells : tot xs Ledger.V=U+9*c-180*(T-p)+4*H
  arc : tot xs Ledger.K=2*R-U
variable {p c H R U : Int} (g : Census p c H R U)
include g
theorem improved : 8*(R+2*H+180*p-17117100000) ≥ tot g.xs Ledger.D := by
  have h := sideSum g.xs; have a := g.branch; have b := g.cells; have := g.arc
  unfold N at a; unfold T at b; omega
theorem withHeavy (d : 0<tot g.xs Ledger.D) (v : R+2*H≤17117100000) : 1≤p := by
  have := improved g; omega
theorem globalBound : 17117100000 ≤ R+2*H+180*p := by
  have h := many g.xs; have a := g.branch; have b := g.cells; have := g.arc
  unfold N at a; unfold T at b; omega
theorem positive (v : R+2*H≤17117099999) : 1≤p := by
  have := globalBound g; omega
theorem collision (hp : p=0) (hr : R=4754750004) : 6181174998≤H := by
  have := globalBound g; omega
theorem double (hp : p=0) (hh : H=5967211248) : 5182677504≤R := by
  have := globalBound g; omega
theorem equal (e : R+2*H+180*p=17117100000) :
    3*(c-16*N-20*p)=tot g.xs Ledger.b ∧
    3*tot g.xs Ledger.b=tot g.xs Ledger.V+tot g.xs Ledger.K := by
  have h := many g.xs; have a := g.branch; have b := g.cells; have := g.arc
  unfold N at a ⊢; unfold T at b; omega
#print axioms sideLoss
#print axioms noHeavyFive
#print axioms sideSum
#print axioms improved
#print axioms withHeavy
#print axioms oddCheck
#print axioms breakPair
#print axioms oddCycle
#print axioms uniqueCheck
#print axioms uniqueAway
#print axioms injectCount
#print axioms vCost
#print axioms yCost
#print axioms heavy
#print axioms accounting
#print axioms localBound
#print axioms rigid
#print axioms many
#print axioms globalBound
#print axioms positive
#print axioms collision
#print axioms double
#print axioms equal
omit g
def model : Ledger where
  b := 0
  V := 1540*(54+48)
  K := 3080*54*52
  Z := 0
  rho := 0
  D := 0
  long := 0
  single := 0
  first := 0
  second := 0
  third := 0
  fourth := 0
  fifth := 0
  partition := by decide
  marks := by decide
  overload := by decide
  cell := by decide
  i1 := by decide
  i2 := by decide
  i3 := by decide
  i4 := by decide
  i5 := by decide
  sides := by decide
  nonneg := by decide
theorem repeated (n : Nat) (f : Ledger → Int) : tot (List.replicate n model) f = n*f model := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    simp only [List.replicate_succ,tot,List.map_cons,List.sum_cons,Int.natCast_succ,Int.add_mul,Int.one_mul] at ih ⊢
    omega
def zeroCounts : Census 0 0 0 (60*T*1431) (3240*T) where
  xs := List.replicate 5187000 model
  branch := by rw [repeated]; decide
  cells := by rw [repeated]; decide
  arc := by rw [repeated]; decide
theorem stillZero : Nonempty (Census 0 0 0 (60*T*1431) (3240*T)) := ⟨zeroCounts⟩
#print axioms repeated
#print axioms stillZero
end S620
