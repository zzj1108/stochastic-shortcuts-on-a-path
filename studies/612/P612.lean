import Std
/- Pointed switch profiles. The finite identifications are proved in the
manuscript and checked separately by check.py. No external Lean imports. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace S612
def bit (p : Bool) : Int := if p then 1 else 0
def patterns : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (patterns n).map (false :: ·) ++ (patterns n).map (true :: ·)
theorem covers (x : List Bool) : x ∈ patterns x.length := by
  induction x with
  | nil => simp [patterns]
  | cons t xs h => cases t <;> simp [patterns,h]
def atC (x : List Bool) (i : Nat) := x[i%x.length]?.getD false
def tally (x : List Bool) (f : Nat → Int) :=
  ((List.range x.length).map (fun j => if atC x j then f j else 0)).sum
def mass (x : List Bool) := tally x (fun _ => 1)
def pairMass (x : List Bool) := tally x (fun j => bit (atC x (j+4)))
def score (x : List Bool) (d : Nat) :=
  tally x (fun j =>
    let l := atC x (j+d)
    let r := atC x (j+x.length-d)
    if l && r then -1 else if l || r then 1 else 0)
def free (x : List Bool) :=
  (List.range x.length).all (fun j => !(atC x j && atC x (j+1)))
def testA (x : List Bool) : Bool :=
  !free x || decide (0 ≤ mass x ∧ mass x ≤ 4 ∧ 0 ≤ score x 2 ∧
    (mass x = 4 → score x 2 = 0))
def testB (x : List Bool) : Bool :=
  let k := mass x
  let q := pairMass x
  let s := score x 1
  decide (0 ≤ q ∧ q ≤ k ∧ q%2=0 ∧ 2*k ≤ 8+q ∧ 0 ≤ k ∧ k ≤ 8 ∧
    5*k+s ≤ 32 ∧ (5*k+s=32 → 6 ≤ k) ∧
    (2*k=8+q → 4 ≤ k) ∧ (k=8 → q=8))
theorem enumA : (patterns 9).all testA = true := by decide +kernel
theorem enumB : (patterns 8).all testB = true := by decide +kernel
structure Left where
  x : List Bool
  size : x.length=9
  valid : free x = true
  closed : Bool
structure Right where
  x : List Bool
  size : x.length=8
def mark (l : Left) := bit l.closed
def marked (l : Left) := if l.closed then mass l.x else 0
theorem left (l : Left) :
    0 ≤ mass l.x ∧ mass l.x ≤ 4 ∧ 0 ≤ score l.x 2 ∧ (mass l.x = 4 → score l.x 2=0) := by
  have t := covers l.x
  rw [l.size] at t
  have h := List.all_eq_true.mp enumA l.x t
  simp [testA,l.valid] at h; omega
theorem right (r : Right) :
    0 ≤ pairMass r.x ∧ pairMass r.x ≤ mass r.x ∧ pairMass r.x%2=0 ∧
    2*mass r.x ≤ 8+pairMass r.x ∧ 0 ≤ mass r.x ∧ mass r.x ≤ 8 ∧
    5*mass r.x+score r.x 1 ≤ 32 ∧ (5*mass r.x+score r.x 1=32 → 6 ≤ mass r.x) ∧
    (2*mass r.x=8+pairMass r.x → 4 ≤ mass r.x) ∧ (mass r.x=8 → pairMass r.x=8) := by
  have t := covers r.x
  rw [r.size] at t
  have h := List.all_eq_true.mp enumB r.x t
  simp [testB] at h; omega
def total {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum
def LA (l : Left) := mass l.x
def RB (r : Right) := mass r.x
def LS (l : Left) := score l.x 2
def RS (r : Right) := score r.x 1
def RQ (r : Right) := pairMass r.x
theorem leftTotals (xs : List Left) :
    0 ≤ total xs LA ∧ total xs LA ≤ 4*(xs.length : Int) ∧
    total xs marked ≤ 4*total xs mark ∧ 0 ≤ total xs LS := by
  induction xs with
  | nil => simp [total]
  | cons t xs ih =>
    have h := left t
    simp only [total,LA,LS,List.map_cons,List.sum_cons,List.length_cons,
      Int.natCast_succ] at ih ⊢
    unfold marked mark bit at ih ⊢
    cases t.closed <;> simp <;> omega
theorem rightTotals (ys : List Right) :
    0 ≤ total ys RQ ∧ total ys RQ ≤ total ys RB ∧ total ys RQ%2=0 ∧
    2*total ys RB ≤ 8*(ys.length : Int)+total ys RQ ∧
    5*total ys RB + total ys RS ≤ 32*(ys.length : Int) := by
  induction ys with
  | nil => simp [total]
  | cons t ys ih =>
    have h := right t
    simp only [total,RB,RS,RQ,List.map_cons,List.sum_cons,List.length_cons,
      Int.natCast_succ] at ih ⊢
    omega

def T : Int := 266266000
def W (p : Int) := 60*(T-p)
def U (a : Int) := 9*(360*T-a)
structure Trace (p a b c g q : Int) : Prop where
  nonneg : 0 ≤ p
  lr : ∃ (xs : List Left) (ys : List Right),
     a = xs.length ∧ b = ys.length ∧ c = total xs mark ∧
     g = total xs LA ∧ g = total ys RB ∧ q = total xs marked ∧ q = total ys RQ ∧
     total xs LS = total ys RS
  cg : 9*c ≤ W p
  gw : g ≤ W p
  mix : W p + 8*b ≤ U a + 2*g
  twice : 2*W p ≤ U a+2*g
structure Bounds (a b c g q : Int) : Prop where
  ge : 0 ≤ g
  ae : g ≤ 4*a
  be : 5*g ≤ 32*b
  qc : q ≤ 4*c
  qg : q ≤ g
  q0 : 0 ≤ q
  q2 : q%2=0
  pair : 2*g ≤ 8*b+q
variable {p a b c g q : Int} (r : Trace p a b c g q)
include r
theorem transport : Bounds a b c g q := by
  obtain ⟨xs,ys,r1,r2,r3,r4,r5,r6,r7,r8⟩ := r.lr
  have := leftTotals xs
  have := rightTotals ys
  constructor <;> omega
def origin (p a b g : Int) := U a+2*g-W p-8*b
def empty (b g q : Int) := 8*b+q-2*g
def unused (c q : Int) := 4*c-q
def remain (p c : Int) := W p-9*c
omit r in
theorem identity (p a b c g q : Int) :
    3*(27*(360*T-a)-100*(T-p)) =
    9*origin p a b g + 9*empty b g q + 9*unused c q + 4*remain p c := by
  unfold origin empty unused remain U W; omega
theorem slacks : 0 ≤ origin p a b g ∧ 0 ≤ empty b g q ∧
    0 ≤ unused c q ∧ 0 ≤ remain p c := by
  have x := transport r; cases x
  have := r.mix; have := r.cg
  unfold origin empty unused remain; omega
theorem main : 100*(T-p) ≤ 27*(360*T-a) := by
  have := slacks r; have := identity p a b c g q; omega
theorem rounding : W p - 4*(W p/9) ≤ U a := by
  have := slacks r
  unfold origin empty unused remain at *
  omega
theorem positivity (k : 94869589630 ≤ a) : 0 < p := by
  have := main r; unfold T at *; omega
theorem smallLoss (k : 360*T - a ≤ 3) : p = T := by
  have := main r; have h := r.gw; have := (transport r).ge; unfold W at h; omega
theorem saturation (k : a = 360*T) :
    p = T ∧ g = 0 ∧ b = 0 ∧ c = 0 ∧ q = 0 := by
  have z := smallLoss r (by omega)
  have t := transport r; cases t
  have x := r.cg; have y := r.mix; have j := r.gw
  unfold U W at *; omega
theorem sharpCorner (k : a=360*T-4) : p=T ∨ p=T-1 := by
  have := main r; have h := r.gw; have := (transport r).ge; unfold W at h; omega
theorem alt : 5*(W p - U a) ≤ 24*b ∧
    5*(2*W p-U a) ≤ 64*b ∧ 2*W p ≤ U a + 8*a := by
  have := r.mix; have := r.twice
  have z := transport r; cases z; omega
theorem extraE (e : Int) (v : 8*b + 8*e + 2*W p ≤ 3240*T+g) :
    8*b+8*e-4*a-3120*T ≤ 120*p ∧ 8*b+40*e-15600*T ≤ 600*p := by
  have z := transport r; cases z; unfold W at *; omega
theorem zeroA (k : p = 0) : a ≤ 94869589629 := by
  have := main r; unfold T at *; omega
theorem zeroBand (k : p = 0) (h : a=94869589629) :
    c=1775106666 ∧
    origin p a b g+empty b g q+unused c q=3 ∧
    remain p c=6 ∧
    (empty b g q = 0 ∨ empty b g q = 2) ∧
    (unused c q = 0 ∨ unused c q=2) := by
  have := slacks r
  have := (transport r).q2
  unfold origin empty unused remain U W T at *
  omega
theorem zeroCases (k : p=0) (h : a=94869589629) :
    (origin p a b g=3 ∧ empty b g q=0 ∧ unused c q=0) ∨
    (origin p a b g=1 ∧ empty b g q=2 ∧ unused c q=0) ∨
    (origin p a b g=1 ∧ empty b g q=0 ∧ unused c q=2) := by
  have := zeroBand r k h
  have := slacks r; omega
theorem zeroMarked (k : p=0) (h : a=94869589629) :
    q=7100426664 ∨ q=7100426662 := by
  have := zeroBand r k h; unfold unused at *; omega
theorem boundLoss (s : Int) (z : 27*(360*T-a)-100*(T-p) ≤ s) :
    3*origin p a b g ≤ s ∧ 3*empty b g q ≤ s ∧ 3*unused c q ≤ s ∧
    4*remain p c ≤ 3*s := by
  have := slacks r; have := identity p a b c g q; omega
theorem rigid (z : 27*(360*T-a)=100*(T-p)) :
    origin p a b g=0 ∧ empty b g q=0 ∧ unused c q=0 ∧ remain p c=0 ∧
    (T-p)%27=0 ∧ (360*T-a)%100=0 := by
  have := boundLoss r 0 (by omega); have := slacks r; omega
omit r
structure Label where
  flag : Bool
  pts : Int
def label (x : List Bool) (d : Nat) (t : Nat → Bool) (j : Nat) : Label :=
  ⟨t j, if atC x (j+d) && atC x (j+x.length-d) then -1
         else if atC x (j+d) || atC x (j+x.length-d) then 1 else 0⟩
def entries (x : List Bool) (d : Nat) (t : Nat → Bool) :=
  ((List.range x.length).filter (atC x)).map (label x d t)
def leftWord (l : Left) := entries l.x 2 (fun _ => l.closed)
def rightWord (y : Right) := entries y.x 1 (fun j => atC y.x (j+4))
def ones (_ : Label) : Int := 1
def flags (v : Label) := bit v.flag
theorem filtered {α : Type} (s : List α) (t : α → Bool) (f : α → Label) (v : Label → Int) :
    total ((s.filter t).map f) v = total s (fun j => if t j then v (f j) else 0) := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    by_cases k : t j <;> simp [total,k] at ih ⊢ <;> exact ih
theorem appendSum (l r : List Int) : (l++r).sum = l.sum+r.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Int.add_assoc]
theorem permSum {l r : List Int} (h : List.Perm l r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2
theorem flat {α : Type} (s : List α) (f : α → List Label) (v : Label → Int) :
    total (s.flatMap f) v = total s (fun j => total (f j) v) := by
  induction s with
  | nil => rfl
  | cons j s ih => simp [total,appendSum] at ih ⊢; exact ih
theorem observeL (l : Left) :
    total (leftWord l) ones = LA l ∧ total (leftWord l) flags = marked l ∧
    total (leftWord l) Label.pts = LS l := by
  unfold leftWord entries
  rw [filtered,filtered,filtered]
  refine ⟨rfl,?_,rfl⟩
  unfold marked flags label bit
  cases l.closed
  · simp [total]
    generalize List.range l.x.length = z
    induction z <;> simp_all
  · rfl
theorem observeR (y : Right) :
    total (rightWord y) ones = RB y ∧ total (rightWord y) flags = RQ y ∧
    total (rightWord y) Label.pts = RS y := by
  unfold rightWord entries
  rw [filtered,filtered,filtered]
  exact ⟨rfl,rfl,rfl⟩
theorem balance (xs : List Left) (ys : List Right)
    (h : (xs.flatMap leftWord).Perm (ys.flatMap rightWord)) :
    total xs LA = total ys RB ∧ total xs marked = total ys RQ ∧ total xs LS = total ys RS := by
  have same (v : Label → Int) : total xs (fun l => total (leftWord l) v) =
      total ys (fun y => total (rightWord y) v) := by
    rw [← flat,← flat]; exact permSum (h.map v)
  have t := same ones
  have u := same flags
  have w := same Label.pts
  simp only [(observeL _).1,(observeR _).1] at t
  simp only [(observeL _).2.1,(observeR _).2.1] at u
  simp only [(observeL _).2.2,(observeR _).2.2] at w
  exact ⟨t,u,w⟩
structure Geometry where
  xs : List Left
  ys : List Right
  same : (xs.flatMap leftWord).Perm (ys.flatMap rightWord)
  count : Int
  pos : 0 ≤ count
  rc : 9*total xs mark ≤ W count
  rg : total xs LA ≤ W count
  rm : W count + 8*ys.length ≤ U xs.length + 2*total xs LA
  rt : 2*W count ≤ U xs.length + 2*total xs LA
theorem realization (s : Geometry) :
    Trace s.count s.xs.length s.ys.length (total s.xs mark) (total s.xs LA) (total s.xs marked) := by
  obtain ⟨m,x,t⟩ := balance _ _ s.same
  exact ⟨s.pos,⟨_,_,rfl,rfl,rfl,rfl,m,rfl,x,t⟩,s.rc,s.rg,s.rm,s.rt⟩
theorem global (s : Geometry) :
    100*(T-s.count) ≤ 27*(360*T-(s.xs.length : Int)) := main (realization s)
theorem noZero (s : Geometry) (z : 94869589630 ≤ s.xs.length) : 0 < s.count :=
  positivity (realization s) (by omega)
#print axioms covers
#print axioms enumA
#print axioms enumB
#print axioms left
#print axioms right
#print axioms leftTotals
#print axioms rightTotals
#print axioms transport
#print axioms identity
#print axioms slacks
#print axioms main
#print axioms rounding
#print axioms positivity
#print axioms smallLoss
#print axioms saturation
#print axioms sharpCorner
#print axioms alt
#print axioms extraE
#print axioms zeroA
#print axioms zeroBand
#print axioms zeroCases
#print axioms zeroMarked
#print axioms boundLoss
#print axioms rigid
#print axioms filtered
#print axioms appendSum
#print axioms permSum
#print axioms flat
#print axioms observeL
#print axioms observeR
#print axioms balance
#print axioms realization
#print axioms global
#print axioms noZero
end S612
