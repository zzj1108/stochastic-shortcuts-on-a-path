import Std
/- Study 855. Finite energy, displacement, overlap and incidence certificates.
   The passage from a Moore graph to the grid and its counting data is in the paper. -/
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
namespace S855

-- A finite-sum proof of the energy estimate. H is given by its action on vectors.
variable {α : Type}
def dot (l : List α) (x y : α → Int) := (l.map fun a => x a * y a).sum
def sq (l : List α) (x : α → Int) := dot l x x

theorem squareNN (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem normNN (l : List α) (x : α → Int) : 0 ≤ sq l x := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    have h := squareNN (x a)
    change 0 ≤ x a * x a + sq t x
    omega

theorem expand (x y : Int) : (2*y+x)*(2*y+x)=4*(y*y)+4*(x*y)+x*x := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
  rw [Int.mul_left_comm y 2 y, Int.mul_left_comm x 2 y, Int.mul_comm y x]
  omega

theorem polar (l : List α) (x y : α → Int) :
    sq l (fun a => 2*y a + x a) = 4*sq l y + 4*dot l x y + sq l x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sq, dot, List.map_cons, List.sum_cons] at *
    rw [expand]
    omega

theorem gridEnergy (l : List α) (H : (α → Int) → α → Int)
    (x : α → Int) (rows cols : List Int)
    (symm : ∀ u v, dot l (H u) v = dot l u (H v))
    (gram : dot l x (H (H x)) + dot l x (H x) =
      56*sq l x - sq rows id - sq cols id) :
    sq l (fun a => 2*H x a + x a) ≤ 225*sq l x := by
  have h : sq l (H x) = dot l x (H (H x)) := symm x (H x)
  rw [polar]
  have := normNN rows id
  have hc := normNN cols id
  omega

-- Two consecutive points of a residue class straddle zero.
theorem gap (z r : Int) (same : z % 7 = r % 7) :
    r*(7-r) + (2*r-7)*z ≤ z*z := by
  have h : 0 ≤ (z-r)*(z-r+7) := by
    by_cases hz : r ≤ z
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc] at *
  rw [Int.mul_comm z r,Int.mul_comm z 7,Int.mul_comm r 7] at h
  omega

theorem gapSum (l : List Int) (r : Int) (same : ∀ z ∈ l, z%7 = r%7) :
    (l.length:Int)*(r*(7-r)) + (2*r-7)*l.sum ≤ sq l id := by
  induction l with
  | nil => simp [sq,dot]
  | cons a t ih =>
    have h := gap a r (same a (by simp))
    have hh := ih (fun z hz => same z (by simp [hz]))
    change _ ≤ a*a + sq t id
    simp only [List.length_cons, List.sum_cons, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.mul_add, Int.one_mul]
    omega

theorem gapRow (l : List Int) (r : Int) (same : ∀ z ∈ l, z%7 = r%7)
    (size : l.length=56) (balance : l.sum=0) : 56*(r*(7-r)) ≤ sq l id := by
  simpa [size,balance] using gapSum l r same

def F := List.range 7
def R : List Nat := [0,1,2,4]
def cost (x : Nat) := x*(7-x)

theorem costs :
    8*(F.map cost).sum=448 ∧ F.all (fun x => cost x ≤ 12) = true := by decide +kernel

-- For d>0 let D=d*sum f^2-(sum f)^2 and use d times the centered vector.
theorem smallImpossible (d D C : Nat) (size : 1 ≤ d ∧ d ≤ 4) (lost : C+12*d ≥ 448)
    (energy : 4*56*d*d*C ≤ 225*56*d*D) (small : D ≤ 5*d) : False := by
  have : d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases this with h|h|h|h <;> subst d <;> omega

def spread (l : List Nat) :=
  l.length * (l.map (fun x => x*x)).sum - l.sum*l.sum
def cheap (l : List Nat) :=
  (List.range 6).any fun a => F.any fun b =>
    spread (l.map fun x => ((a+1)*x+b)%7) ≤ 5*l.length
def fan (l : List Nat) :=
  [1,6].any fun u => F.any fun c => l.isPerm (R.map (fun x => (u*x+c)%7))

theorem normalized :
    cheap [0,1] && F.all (fun a => cheap [0,1,a] &&
      F.all (fun b => cheap [0,1,a,b] || fan [0,1,a,b])) = true := by
  decide +kernel

theorem dilations :
    (List.range 6).all (fun v =>
      let t := R.map fun a => ((v+1)*a)%7
      (t.isPerm R || t.isPerm [0,3,5,6]) &&
      [1,2,4].any (fun u => let w := (u*(v+1))%7; w==1 || w==3)) = true := by
  decide +kernel

-- The three readings at a mixed target other than the target itself.
def ts : List (List Nat) :=
  R.flatMap fun a => R.flatMap fun b => R.map fun c => [a,b,c]
def score1 (x : Nat) : Int := if x=0 then 4 else if x=1 then -8 else if x=2 then 1 else -2
def score3 (x : Nat) : Int := if x=0 then -2 else if x=1 then 0 else if x=2 then 2 else -1
def good3 (l : List Nat) := l == [0,0,0] || l.isPerm [1,2,4]

theorem tripleTest :
    (ts.all (fun t => (t.sum%7 != 1 || (t.map score1).sum == 0) &&
      (t.sum%7 != 3 || (t.map score3).sum == 0) &&
      (t.sum%7 != 0 || good3 t))) = true ∧
    (R.map score1).sum = -5 ∧ (R.map score3).sum = -1 := by decide +kernel

theorem noTranslate (w : Int) (score : w = -5 ∨ w = -1)
    (balance : 168*w = 0) : False := by omega

theorem uniform (a b c d u v w : Nat) (shared : a=b ∧ b=c ∧ c=d)
    (total : a+b+c+d=56) (mass : a+u+v+w=56)
    (equal : 56-u=56-v ∧ 56-v=56-w) : a=14 ∧ u=14 ∧ v=14 ∧ w=14 := by omega

theorem mismatch (hits : Nat) (m : hits ≤ 4*14) : 168 ≤ 4*56-hits := by omega

-- Nonnegative convolution constraints used before inspecting the words.
theorem translates : F.all (fun a =>
    (R.filter fun b => R.contains ((a+b)%7)).length == (if a==0 then 4 else 2)) = true := by
  decide +kernel

theorem histogram (n c : Nat) (cap : n ≤ 7) (avg : 56*c=14*n) : c ≤ 1 := by omega
theorem once (n : Nat) (h : 4*n+2*(7-n)=16) : n=1 := by omega

def reps : List (List Nat) := [[1,2,3],[3,5,6],[1,2,5],[1,2,6]]
def digits := [1,2,3,4,5,6]
def orbit (l : List Nat) := reps.any fun a => [1,2,4].any fun u =>
  let w := a.map fun v => (u*v)%7
  l.isPerm w || l.isPerm (digits.filter fun v => !(w.contains v))

theorem partitions :
    digits.all (fun a => digits.all (fun b => digits.all (fun c =>
    !(a < b && b < c) || orbit [a,b,c]))) = true := by decide +kernel

-- Six outputs. After dilation the omitted value is 6.
theorem allowed6 :
    F.all (fun a => (R.all (fun b => (a+b)%7 != 6)) == [0,1,3].contains a) = true := by
  decide +kernel

theorem sixShifts (z o t : Nat) (total : z+o+t=4)
    (sum : (o+3*t)%7=1) (capacity : 1+z+o ≤ 4) : z=0 ∧ o=2 ∧ t=2 := by
  have h : o+3*t=1 ∨ o+3*t=8 := by omega
  omega

theorem noAllZero (c₀ c₁ c₂ c₄ : Nat) (h : c₀+c₁+c₂+c₄ ≤ 6)
    (q : 4*c₀ ≥ 5 ∧ 4*c₁ ≥ 5 ∧ 4*c₂ ≥ 5 ∧ 4*c₄ ≥ 5) : False := by omega

-- A word is x0,x1,x2,x3,y0,y1,y2 in the order of Section 8.
abbrev Word := List Nat
def words : List Word := R.flatMap fun a =>
  (R.erase a).flatMap fun b =>
  ((R.erase a).erase b).flatMap fun c =>
  (ts.filter good3).map fun t => [a,b,c] ++ (((R.erase a).erase b).erase c) ++ t

def plus7 (a b : Nat) := (a+b)%7
def paths (m : Nat) (A B w : Word) :=
  let x := w.take 4
  let y := w.drop 4
  List.zipWith plus7 (0::A) x ++ List.zipWith plus7 B y ++
    List.zipWith plus7 (x.drop (4-m)) (y.drop (3-m))
def atPos (w : Word) (k v : Nat) : Int := if w[k]? = some v then 1 else 0
def cover (m : Nat) (A B H : Word) (costFn : Word → Int) (c : Int) :=
  words.all fun w => !(H.isPerm (paths m A B w)) || decide (c ≤ costFn w)

theorem wordCount : words.length=168 := by decide +kernel
theorem cover123 : cover 0 [1,2,3] [4,5,6] F
    (fun w => atPos w 0 0 + atPos w 0 1 + atPos w 1 0) 1 = true := by decide +kernel
theorem cover356 : cover 0 [3,5,6] [1,2,4] F
    (fun w => atPos w 0 0) 1 = true := by decide +kernel
theorem cover125 : cover 0 [1,2,5] [3,4,6] F
    (fun w => atPos w 2 0) 1 = true := by decide +kernel
theorem cover126 : cover 0 [1,2,6] [3,4,5] F
    (fun w => atPos w 0 0 + atPos w 0 2 + atPos w 0 4) 1 = true := by decide +kernel
theorem coverSplit : cover 1 [1,3] [1,3] (List.range 6)
    (fun w => atPos w 6 2 - atPos w 2 0 - atPos w 4 4) 0 = true := by decide +kernel
theorem coverRepeat : cover 1 [1,1] [3,3] (List.range 6)
    (fun w => 1 - atPos w 4 0) 1 = true := by decide +kernel
theorem coverTwo : cover 2 [0] [0] [0,0,1,2,4]
    (fun w => atPos w 4 0) 1 = true := by decide +kernel
theorem coverThree : cover 3 [] [] R
    (fun w => atPos w 0 0 + atPos w 4 0) 1 = true := by decide +kernel

def total (l : List Word) (f : Word → Int) := (l.map f).sum
def Flat (l : List Word) :=
  l.length = 56 ∧ ∀ k : Nat, k<7 → ∀ v ∈ R, total l (fun w => atPos w k v) = 14
def Fits (l : List Word) (m : Nat) (A B H : Word) :=
  ∀ w ∈ l, w ∈ words ∧ H.isPerm (paths m A B w) = true

theorem integrate (l : List Word) (m : Nat) (A B H : Word)
    (f : Word → Int) (c : Int) (certificate : cover m A B H f c = true)
    (ok : Fits l m A B H) : (l.length:Int)*c ≤ total l f := by
  induction l with
  | nil => simp [total]
  | cons w t ih =>
    obtain ⟨h,k⟩ := ok w (by simp)
    have hc := List.all_eq_true.mp certificate w h
    simp only [k, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
    have ht := ih (fun x hx => ok x (by simp [hx]))
    change _ ≤ f w + total t f
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem totalAdd (l : List Word) (f g : Word → Int) :
    total l (fun w => f w + g w) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons w t ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega
theorem totalSub (l : List Word) (f g : Word → Int) :
    total l (fun w => f w - g w) = total l f - total l g := by
  induction l with
  | nil => rfl
  | cons w t ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega
theorem totalOne (l : List Word) : total l (fun _ => 1) = (l.length:Int) := by
  induction l with
  | nil => rfl
  | cons w t ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons, Int.natCast_add] at *
    omega

theorem reject123 (l : List Word) (flat : Flat l) (ok : Fits l 0 [1,2,3] [4,5,6] F) : False := by
  have h := integrate l 0 [1,2,3] [4,5,6] F _ 1 cover123 ok
  simp only [totalAdd, totalSub, totalOne, flat.1] at h
  have h00 := flat.2 0 (by decide) 0 (by decide)
  have h01 := flat.2 0 (by decide) 1 (by decide)
  have h10 := flat.2 1 (by decide) 0 (by decide)
  omega

theorem reject356 (l : List Word) (flat : Flat l) (ok : Fits l 0 [3,5,6] [1,2,4] F) : False := by
  have h := integrate l 0 [3,5,6] [1,2,4] F _ 1 cover356 ok
  simp only [totalAdd, totalSub, totalOne, flat.1] at h
  have h00 := flat.2 0 (by decide) 0 (by decide)
  omega

theorem reject125 (l : List Word) (flat : Flat l) (ok : Fits l 0 [1,2,5] [3,4,6] F) : False := by
  have h := integrate l 0 [1,2,5] [3,4,6] F _ 1 cover125 ok
  simp only [totalAdd, totalSub, totalOne, flat.1] at h
  have h20 := flat.2 2 (by decide) 0 (by decide)
  omega

theorem reject126 (l : List Word) (flat : Flat l) (ok : Fits l 0 [1,2,6] [3,4,5] F) : False := by
  have h := integrate l 0 [1,2,6] [3,4,5] F _ 1 cover126 ok
  simp only [totalAdd, totalSub, totalOne, flat.1] at h
  have h00 := flat.2 0 (by decide) 0 (by decide)
  have h02 := flat.2 0 (by decide) 2 (by decide)
  have h04 := flat.2 0 (by decide) 4 (by decide)
  omega

theorem rejectSplit (l : List Word) (flat : Flat l) (ok : Fits l 1 [1,3] [1,3] (List.range 6)) : False := by
  have h := integrate l 1 [1,3] [1,3] (List.range 6) _ 0 coverSplit ok
  simp only [totalAdd, totalSub, totalOne, flat.1] at h
  have h62 := flat.2 6 (by decide) 2 (by decide)
  have h20 := flat.2 2 (by decide) 0 (by decide)
  have h44 := flat.2 4 (by decide) 4 (by decide)
  omega

theorem rejectRepeat (l : List Word) (flat : Flat l) (ok : Fits l 1 [1,1] [3,3] (List.range 6)) : False := by
  have h := integrate l 1 [1,1] [3,3] (List.range 6) _ 1 coverRepeat ok
  simp only [totalAdd, totalSub, totalOne, flat.1] at h
  have h40 := flat.2 4 (by decide) 0 (by decide)
  omega

theorem rejectTwo (l : List Word) (flat : Flat l) (ok : Fits l 2 [0] [0] [0,0,1,2,4]) : False := by
  have h := integrate l 2 [0] [0] [0,0,1,2,4] _ 1 coverTwo ok
  simp only [totalAdd, totalSub, totalOne, flat.1] at h
  have h40 := flat.2 4 (by decide) 0 (by decide)
  omega

theorem rejectThree (l : List Word) (flat : Flat l) (ok : Fits l 3 [] [] R) : False := by
  have h := integrate l 3 [] [] R _ 1 coverThree ok
  simp only [totalAdd, totalSub, totalOne, flat.1] at h
  have h00 := flat.2 0 (by decide) 0 (by decide)
  have h40 := flat.2 4 (by decide) 0 (by decide)
  omega

def Reduced (l : List Word) :=
  Fits l 0 [1,2,3] [4,5,6] F ∨ Fits l 0 [3,5,6] [1,2,4] F ∨
  Fits l 0 [1,2,5] [3,4,6] F ∨ Fits l 0 [1,2,6] [3,4,5] F ∨
  Fits l 1 [1,3] [1,3] (List.range 6) ∨ Fits l 1 [1,1] [3,3] (List.range 6) ∨
  Fits l 2 [0] [0] [0,0,1,2,4] ∨ Fits l 3 [] [] R

theorem noOverlap (l : List Word) (flat : Flat l) (geometry : Reduced l) : False := by
  rcases geometry with h|h|h|h|h|h|h|h
  · exact reject123 l flat h
  · exact reject356 l flat h
  · exact reject125 l flat h
  · exact reject126 l flat h
  · exact rejectSplit l flat h
  · exact rejectRepeat l flat h
  · exact rejectTwo l flat h
  · exact rejectThree l flat h

theorem routeSum (first second direct mixed constants residual : Int)
    (route : (first+second)%7 = direct%7)
    (latin : first%7 = 0) (split : (-second)%7 = (mixed+constants)%7)
    (slots : (residual+constants)%7=0) :
    mixed%7 = (residual-direct)%7 ∧ (mixed+direct)%7=residual%7 := by omega

theorem forcedFifth (n : Nat) (pos : n≥1) (bound : n≤56)
    (multiple : n%56=0) : n=56 := by omega

-- Incidence arithmetic. At degree five, four low neighbours consume
-- one full slot on each of four distinct residues.
theorem capacity (n slots : Nat) (h : 14*n ≤ 56*slots) (hn : n ≥ 5) :
    slots ≥ 2 := by omega

theorem spare (a b c d u : Nat) (mass : a+b+c+d+u=5)
    (pos : a≥1 ∧ b≥1 ∧ c≥1 ∧ d≥1) :
    a=2 ∨ b=2 ∨ c=2 ∨ d=2 ∨ u=1 := by omega

theorem sameSide (d p : Nat) (heavy : p ≥ 5)
    (a b c e : Nat) (sum : a+b+c+e ≤ d)
    (loads : 14*p ≤ 56*a ∧ 14*p ≤ 56*b ∧ 14*p ≤ 56*c ∧ 14*p ≤ 56*e) :
    8 ≤ d := by
  obtain ⟨ha,hb,hc,he⟩ := loads
  have h₁ := capacity p a ha heavy
  have h₂ := capacity p b hb heavy
  have h₃ := capacity p c hc heavy
  have h₄ := capacity p e he heavy
  omega

theorem opposite (d p q a : Nat) (mass : a+6 ≤ d)
    (zero : 14*(p+q) ≤ 56*a) (both : p>0 ∧ q>0) :
    7 ≤ d ∧ (p+q ≥ 5 → 8 ≤ d) := by omega

def admissible (v : Nat × Nat) : Prop :=
  5 ≤ v.1 ∧ v.2 ≤ v.1 ∧ (v.1=5 → v.2≤3) ∧ (v.1<8 → v.2≤4)

theorem charge (d k : Nat) (h : admissible (d,k)) : 16+3*k ≤ 5*d := by
  simp only [admissible] at h
  omega

def degrees (l : List (Nat × Nat)) := (l.map Prod.fst).sum
def linksToLow (l : List (Nat × Nat)) := (l.map Prod.snd).sum

theorem chargeAll (l : List (Nat × Nat)) (ok : ∀ v ∈ l, admissible v) :
    16*l.length + 3*linksToLow l ≤ 5*degrees l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons v t ih =>
    have hh := charge v.1 v.2 (ok v (by simp))
    have ht := ih (fun x hx => ok x (by simp [hx]))
    simp only [List.length_cons, degrees,linksToLow,List.map_cons,List.sum_cons] at *
    omega

theorem floorAll (l : List (Nat × Nat)) (ok : ∀ v ∈ l, admissible v) :
    5*l.length ≤ degrees l ∧
    (5*l.length = degrees l → ∀ v ∈ l, v.1=5) := by
  induction l with
  | nil => simp [degrees]
  | cons v t ih =>
    obtain ⟨hl,he⟩ := ih (fun x hx => ok x (by simp [hx]))
    have h := (ok v (by simp)).1
    rw [List.length_cons]
    change _ ≤ v.1+degrees t ∧ (_ = v.1+degrees t → _)
    constructor
    · omega
    · intro e w hw
      rcases List.mem_cons.mp hw with eq|rest
      · subst w; omega
      · exact he (by omega) w rest

theorem edgeBound (l : List (Nat × Nat)) (L E : Nat)
    (ok : ∀ v ∈ l, admissible v) (card : L+l.length=56)
    (cut : linksToLow l=4*L) (hand : 2*E=4*L+degrees l) :
    E ≥ 128 ∧ (E=128 → L=24 ∧ l.length=32 ∧ ∀ v ∈ l, v.1=5) := by
  have h := chargeAll l ok
  obtain ⟨hf,he⟩ := floorAll l ok
  constructor
  · omega
  · intro ht
    exact ⟨by omega, by omega, he (by omega)⟩

theorem tightCut (k rest : Nat) (cap : k≤3) (others : rest ≤ 31*3)
    (total : k+rest = 4*24) : k=3 := by omega

theorem rooted (marks triples : Nat) (lower : 57*128 ≤ marks)
    (cap : marks ≤ 3*triples) : 2432 ≤ triples ∧ 7904000 ≤ 3250*triples := by omega



def seed : List (List Nat) :=
 [[0,1,2,3,4,5,6,7],[1,2,0,4,5,6,7,3],[2,0,1,5,6,7,3,4],
  [3,4,6,1,7,2,5,0],[4,5,7,0,1,3,2,6],[5,6,3,7,0,1,4,2],
  [6,7,4,2,3,0,1,5],[7,3,5,6,2,4,0,1]]
def val (s : List Nat) (i : Nat) := s[i]?.getD 99
def q (i y : Nat) := val (seed[i]?.getD []) y
def col (j : Nat) := seed.map fun r => val r j
def symb (j : Nat) := seed.map fun r => r.idxOf j
def invCount : List Nat → Nat
  | [] => 0
  | x::xs => (xs.filter (· < x)).length + invCount xs
def test8 (s : List Nat) (sign : Nat) :=
  s.length == 8 && (List.range 8).all (fun i => s.contains i) && invCount s % 2 == sign

theorem seedSigns :
    (seed.all (fun r => test8 r 0) &&
     (List.range 8).all (fun i => test8 (col i) 0 && test8 (symb i) 1)) = true := by
  decide +kernel

theorem seedCycles :
    (List.range 8).all (fun y => q 0 y == y &&
     (List.range 7).all (fun i => q (i+1) (q (i+1) y) != y)) = true := by
  decide +kernel

-- Seed and vertical trade from Study 854. The horizontal trade uses a Klein four group.
def support : List Nat := [1,2,3,5]
def shift (h y : Nat) := if support.contains h then
  val support ((support.idxOf h) ^^^ (y%4)) else h

theorem trade :
  (List.range 8).all (fun y =>
    let p := support.map (fun h => shift h y)
    p.isPerm support && invCount p % 2 == 0) = true ∧
  support.all (fun h =>
    ((List.range 8).map (fun y => shift h y)).isPerm (support ++ support)) = true := by
  decide +kernel

def entry (h i v : Nat) : Nat :=
  let x := v/8
  let y := v%8
  let u := if i=0 then shift h y else h
  let j := if h=6 ∧ x=0 ∧ i<3 then (i+1)%3 else i
  (x+u)%7*8 + q j y

def rowOK (h i : Nat) : Bool :=
  (List.range 56).all fun v => entry h i (entry h i v) != v

theorem allSquares :
    (List.range 55).all (fun i => rowOK ((i+1)/8) ((i+1)%8)) = true := by
  decide +kernel

def coeff : List Nat := [2,4,3,5,0,5,2,1]
def horizontal (y : Nat) := ((List.range 8).map
  (fun i => val coeff i * shift 1 ((seed[i]?.getD []).idxOf y))).sum % 7

theorem isolate :
    (List.range 8).map horizontal = [1,0,0,0,0,0,0,0] := by decide +kernel

def a (v : Nat) := ((v/8 + (if v%8=0 then 1 else 0))%7)*8 + v%8
def b (v : Nat) := entry 4 0 (entry 4 0 (entry 6 0 v))
def comm (v : Nat) := if v=0 then 8 else if v=8 then 1 else if v=1 then 0 else v

theorem commutator :
    (List.range 56).all (fun v => a (b v) == comm (b (a v))) = true := by
  decide +kernel

theorem links :
    ((List.range 8).all (fun i => q i 0 == i && q i 1 == q 1 i) &&
      q 3 3 == 1 && q 3 4 == 7) = true := by decide +kernel

-- At equality a high vertex has two remaining rows, each mixed.
-- Its aggregate load is 14 on the four core residues plus 56 at s.
-- Normalise the first core to R. The second is R or -R.
def neg7 (a : Nat) := (7-a)%7
def reverseR := R.map neg7
def massAt (S : List Nat) (s r : Nat) :=
  (if S.contains r then 14 else 0) + (if s=r then 56 else 0)
def joint (T : List Nat) (s t r : Nat) :=
  min (massAt R s r) (massAt T t (neg7 r))
def compatible (T : List Nat) (s t : Nat) : Bool :=
  (F.map (joint T s t)).sum ≥ 56 &&
  massAt R s s ≤ 55 + joint T s t s &&
  massAt T t t ≤ 55 + joint T s t (neg7 t)

theorem alternatingExtra :
    [R,reverseR].all (fun T => F.all (fun s => F.all (fun t =>
      !(compatible T s t) || (neg7 s == t)))) = true := by
  decide +kernel

theorem sparePair : F.all (fun s =>
    [1,2,4].any (fun r => r != s && neg7 r != s && neg7 r != neg7 s && r != neg7 s)) = true := by
  decide +kernel

theorem cycleBalance (p q : Nat) (loads : 14*p=14*q) :
    p=q ∧ (p+q)%2=0 := by omega

theorem typeSplit (p q a b : Nat) (size : p+q=32) (balance : p=q)
    (links : 4*a=3*p ∧ 4*b=3*q) :
    p=16 ∧ q=16 ∧ a=12 ∧ b=12 := by omega

end S855
#print axioms S855.squareNN
#print axioms S855.normNN
#print axioms S855.expand
#print axioms S855.polar
#print axioms S855.gridEnergy
#print axioms S855.gap
#print axioms S855.gapSum
#print axioms S855.gapRow
#print axioms S855.costs
#print axioms S855.smallImpossible
#print axioms S855.normalized
#print axioms S855.dilations
#print axioms S855.tripleTest
#print axioms S855.noTranslate
#print axioms S855.uniform
#print axioms S855.mismatch
#print axioms S855.translates
#print axioms S855.histogram
#print axioms S855.once
#print axioms S855.partitions
#print axioms S855.allowed6
#print axioms S855.sixShifts
#print axioms S855.noAllZero
#print axioms S855.wordCount
#print axioms S855.cover123
#print axioms S855.cover356
#print axioms S855.cover125
#print axioms S855.cover126
#print axioms S855.coverSplit
#print axioms S855.coverRepeat
#print axioms S855.coverTwo
#print axioms S855.coverThree
#print axioms S855.integrate
#print axioms S855.totalAdd
#print axioms S855.totalSub
#print axioms S855.totalOne
#print axioms S855.reject123
#print axioms S855.reject356
#print axioms S855.reject125
#print axioms S855.reject126
#print axioms S855.rejectSplit
#print axioms S855.rejectRepeat
#print axioms S855.rejectTwo
#print axioms S855.rejectThree
#print axioms S855.noOverlap
#print axioms S855.routeSum
#print axioms S855.forcedFifth
#print axioms S855.capacity
#print axioms S855.spare
#print axioms S855.sameSide
#print axioms S855.opposite
#print axioms S855.charge
#print axioms S855.chargeAll
#print axioms S855.floorAll
#print axioms S855.edgeBound
#print axioms S855.tightCut
#print axioms S855.rooted
#print axioms S855.seedSigns
#print axioms S855.seedCycles
#print axioms S855.trade
#print axioms S855.allSquares
#print axioms S855.isolate
#print axioms S855.commutator
#print axioms S855.links
#print axioms S855.alternatingExtra
#print axioms S855.sparePair
#print axioms S855.cycleBalance
#print axioms S855.typeSplit
