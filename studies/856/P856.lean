import Std
/- Study 856. Seven labels. See the verification guide for the geometric inputs. -/
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
namespace S856

def F := List.range 7
def R : List Nat := [0,1,2,4]
def perms := R.flatMap fun a => (R.erase a).flatMap fun b =>
  ((R.erase a).erase b).map fun c => [a,b,c] ++ (((R.erase a).erase b).erase c)
def triples (l : List Nat) :=
  l.flatMap fun a => l.flatMap fun b => l.map fun c => [a,b,c]
def tri := F.flatMap fun a => (F.filter (fun b => a ≤ b)).flatMap fun b =>
  (F.filter (fun c => b ≤ c)).map fun c => [a,b,c]
def quad := tri.flatMap fun w => (F.filter (fun d => w.getLast?.getD 0 ≤ d)).map fun d => w ++ [d]

theorem sizes : perms.length = 24 ∧ tri.length = 84 ∧ quad.length = 210 := by decide +kernel

-- h is the shift of a pure pair. A and B are sums of the exclusive shifts.
theorem massMoment (h A B W N : Int)
    (perInput : W%7 = (A+B+h)%7)
    (aggregate : (4*W)%7 = (4*A+4*B+N)%7) :
    N%7 = (4*h)%7 := by omega

theorem disjoint (h A B W : Int) (small : 0 ≤ h ∧ h < 7)
    (perInput : W%7 = (A+B+h)%7)
    (aggregate : (4*W)%7 = (4*A+4*B)%7) : h=0 := by
  have ht := massMoment h A B W 0 perInput (by simpa using aggregate)
  omega

theorem normalise : (List.range 6).all (fun x =>
    [1,2,4].any fun u =>
     let v := ((x+1)*u)%7
     v==1 || v==3) = true ∧
    (List.range 6).all (fun x => [1,2,4].any (fun u =>
      let v := ((x+1)*u)%7
      v==1 || v==6)) = true := by decide +kernel

-- At overlap one the normalised histogram N is a convex combination of
-- the 24 assignment histograms. Each cut is an integer weight and its floor.
def atN (w : List Nat) (i : Nat) := w[i]?.getD 99
def score (w t : List Nat) := (t.map (atN w)).sum
abbrev Cut := List Nat × Nat
def assignment (s : Nat) (p : List Nat) :=
  List.zipWith (fun x y => (x+s*y)%7) R p
def validCuts (s : Nat) (cs : List Cut) :=
  cs.all fun c => perms.all fun p => c.2 ≤ score c.1 (assignment s p)
def passes (cs : List Cut) (n : List Nat) :=
  cs.all fun c => c.2 ≤ score c.1 n
def reduced (h : Nat) (cs : List Cut) :=
  quad.filter fun n => n.sum%7 == (4*h)%7 && passes cs n

def cuts0 : List Cut := [([2,3,3,0,0,1,2],4), ([2,0,1,2,1,2,0],3), ([1,2,0,2,0,1,3],3), ([1,1,2,2,3,0,0],3), ([2,0,2,3,1,3,1],5), ([1,0,1,0,1,1,0],1), ([1,1,2,2,0,3,3],4), ([4,2,0,0,3,1,4],4), ([2,0,5,3,1,6,4],8)]
theorem floor0 : validCuts 6 cuts0 = true := by decide +kernel
theorem narrow0 : reduced 1 cuts0 = [[0,2,3,6]] := by decide +kernel

def cuts1 : List Cut := [([3,1,2,0,2,0,1],4), ([0,1,2,2,3,1,2],5), ([0,1,2,1,0,1,0],2), ([0,2,0,0,1,1,1],2), ([2,3,3,2,1,1,0],5), ([0,3,1,2,2,2,3],6), ([3,1,3,1,2,0,2],5), ([5,3,1,0,4,2,0],6)]
theorem floor1 : validCuts 1 cuts1 = true := by decide +kernel
theorem narrow1 : reduced 1 cuts1 = [[1,2,4,4]] := by decide +kernel

def cuts2 : List Cut := [([3,2,1,0,2,1,0],4), ([0,1,2,2,3,1,2],5), ([1,1,1,1,0,0,0],1), ([0,0,1,2,3,1,2],3), ([0,1,1,1,0,1,0],1), ([0,3,0,1,1,2,2],3), ([0,4,2,2,2,3,3],8), ([0,2,6,3,0,4,1],6)]
theorem floor2 : validCuts 1 cuts2 = true := by decide +kernel
theorem narrow2 : reduced 3 cuts2 = [[1,2,4,5]] := by decide +kernel

-- Encode histogram entries as base-16 digits. A+B+N has entries <= 10.
def pack (w : List Nat) := (w.map fun t => 1 <<< (4*t)).sum
def mask := 3 * pack F
def shifts (s : Nat) (w : List Nat) :=
  (w.map fun a => pack (R.map fun t => (a+s*t)%7)).sum
def records (s : Nat) := tri.map fun a => (a, shifts s a)
def choices (s : Nat) (n : List Nat) :=
  (records 1).flatMap fun a =>
    ((records s).filter fun b =>
      (a.2 + b.2 + pack n) &&& mask == 0).map fun b => (a.1,b.1)
def five : List (List Nat × List Nat) := [([0,2,4],[0,2,5]), ([0,5,6],[5,5,6]), ([1,1,3],[1,1,6]), ([1,4,5],[1,4,5]), ([3,4,4],[2,3,4])]

theorem shiftSame : choices 6 [0,2,3,6] = five := by decide +kernel
theorem shiftOpp1 : choices 1 [1,2,4,4] = [] := by decide +kernel
theorem shiftOpp3 : choices 1 [1,2,4,5] = [] := by decide +kernel
theorem target : five.all (fun p =>
    shifts 1 p.1 + shifts 6 p.2 + pack [0,2,3,6] == 4*pack F) = true := by decide +kernel

abbrev Word := List Nat
def Ys := ((triples R).map fun y => y ++ [(20-y.sum)%7]).filter
    (fun y => R.contains (atN y 3))
def allWords := perms.flatMap fun x => Ys.map fun y => x ++ y

def output (a b w : Word) : Nat :=
  let x := w.take 4
  let y := w.drop 4
  pack (List.zipWith (fun v t => (v+t)%7) x a) +
  pack (List.zipWith (fun v t => (t+7-v)%7) y b) +
  pack [(atN w 3 + 7 - atN w 7)%7]

def indicator (w : Word) (j r : Nat) := if w[j]?=some r then 1 else 0
abbrev Term := Nat × Nat × Nat
def points (ts : List Term) (w : Word) :=
  (ts.map (fun t => t.2.2 * indicator w t.1 t.2.1)).sum
def totalWeight (ts : List Term) := (ts.map fun t => t.2.2).sum
def restricted (ts : List Term) := ts.all (fun t => t.1 < 8 && R.contains t.2.1)
def valid (a b : Word) (ts : List Term) (k : Nat) :=
  restricted ts && totalWeight ts < 4*k &&
  (allWords.all (fun w => output a b w != pack F || decide (k ≤ points ts w)))

theorem wordSize : Ys.length=38 ∧ allWords.length=912 := by decide +kernel

def tally (l : List Word) (f : Word → Nat) := (l.map f).sum
def Uniform (l : List Word) := l.length=56 ∧
  ∀ j : Nat, j<8 → ∀ r ∈ R, tally l (fun w => indicator w j r)=14
def Fits (l : List Word) (a b : Word) :=
  ∀ w ∈ l, w ∈ allWords ∧ output a b w = pack F

theorem sumHead (l : List Word) (t : Term) (ts : List Term) :
    tally l (points (t::ts)) =
      t.2.2*tally l (fun w => indicator w t.1 t.2.1) + tally l (points ts) := by
  induction l with
  | nil => simp [tally]
  | cons w l ih =>
    simp only [tally,points,List.map_cons,List.sum_cons, Nat.mul_add] at *
    omega

theorem sumTerms (l : List Word) (ts : List Term) (flat : Uniform l)
    (res : restricted ts = true) :
    tally l (points ts) = 14*totalWeight ts := by
  induction ts with
  | nil =>
    suffices z : ∀ u : List Word, tally u (points [])=0 by simpa [totalWeight] using z l
    intro u
    induction u with
    | nil => rfl
    | cons w t ih =>
      change 0 + tally t (points []) = 0
      omega
  | cons t ts ih =>
    simp [restricted] at res
    have h := ih (by simpa [restricted] using res.2)
    rw [sumHead, flat.2 t.1 res.1.1 t.2.1 res.1.2, h]
    change _ = 14 * (t.2.2 + totalWeight ts)
    omega

theorem chargeWords (l : List Word) (a b : Word) (ts : List Term) (k : Nat)
    (checked : valid a b ts k = true) (fit : Fits l a b) :
    l.length*k ≤ tally l (points ts) := by
  induction l with
  | nil => simp [tally]
  | cons w l ih =>
    obtain ⟨hw,hf⟩ := fit w (by simp)
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 w hw
    simp [hf] at h
    have ht := ih (fun u hu => fit u (by simp [hu]))
    rw [List.length_cons, Nat.add_mul]
    change _ ≤ points ts w + tally l (points ts)
    omega

theorem contradictionWords (l : List Word) (a b : Word) (ts : List Term) (k : Nat)
    (flat : Uniform l) (checked : valid a b ts k = true) (fit : Fits l a b) : False := by
  have h := chargeWords l a b ts k checked fit
  have p := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
  rw [sumTerms l ts flat p.1, flat.1] at h
  have z := of_decide_eq_true p.2
  omega

def terms0 : List Term := [(0,2,2),(1,4,1),(2,0,1),(2,2,2),(4,1,2),(4,4,2),(5,0,2),(6,1,2),(6,2,2),(7,0,1),(7,1,1),(7,2,1)]
theorem check0 : valid [0,2,4] [0,2,5] terms0 5 = true := by decide +kernel

def terms1 : List Term := [(1,4,1),(2,4,1),(3,4,1),(6,0,1),(6,4,1),(7,0,1),(7,2,1)]
theorem check1 : valid [0,5,6] [5,5,6] terms1 2 = true := by decide +kernel

def terms2 : List Term := [(2,1,1),(7,1,1),(7,2,1)]
theorem check2 : valid [1,1,3] [1,1,6] terms2 1 = true := by decide +kernel

def terms3 : List Term := [(0,1,5),(0,2,5),(1,0,2),(2,4,1),(3,4,1),(4,1,3),(4,2,5),(5,1,6),(5,2,4),(5,4,3),(6,0,2),(6,2,6),(7,0,1),(7,1,3)]
theorem check3 : valid [1,4,5] [1,4,5] terms3 12 = true := by decide +kernel

def terms4 : List Term := [(0,0,3),(0,4,1),(3,0,2),(3,1,1),(4,2,1),(5,0,2),(5,4,1),(6,1,2),(6,4,1),(7,4,1)]
theorem check4 : valid [3,4,4] [2,3,4] terms4 4 = true := by decide +kernel

theorem rejectFive (l : List Word) (a b : Word) (flat : Uniform l)
    (shape : (a,b) ∈ five) (fit : Fits l a b) : False := by
  simp [five] at shape
  rcases shape with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact contradictionWords l _ _ _ _ flat check0 fit
  · exact contradictionWords l _ _ _ _ flat check1 fit
  · exact contradictionWords l _ _ _ _ flat check2 fit
  · exact contradictionWords l _ _ _ _ flat check3 fit
  · exact contradictionWords l _ _ _ _ flat check4 fit

-- Two exceptional high neighbours. If the shifts differ, invariance forces
-- the residue function to vanish (a missing colour supplies the zero).
theorem exceptional (f g : Nat → Nat) (a b : Nat)
    (regular : ∀ t : Nat, (f t+g t)%7=0)
    (translated : ∀ t : Nat, (f ((t+7-a)%7)+g ((t+7-b)%7))%7=0)
    (x : Nat) (hx : x<7) :
    f ((x+b+7-a)%7)%7=f x%7 := by
  have h := translated (x+b)
  have e : (x+b+7-b)%7=x := by omega
  rw [e] at h
  have h' := regular x
  omega

theorem orbit7 :
    (List.range 6).all (fun u => F.all fun x =>
      ((F.map (fun n => (x+n*(u+1))%7)).isPerm F)) = true := by decide +kernel

theorem zeroTight (A B SI SJ W h : Int) (small : 0 ≤ h ∧ h < 7)
    (perInput : W%7=(A+B+SI-SJ+h)%7)
    (pooled : (8*W)%7=(8*(A+B+SI-SJ))%7) : h=0 := by omega

-- Local and global incidence bounds. T = 280-L+X = 2E.
theorem equality128 (other zeros : Nat)
    (opp : other=12) (forced : other ≤ zeros) (cap : zeros ≤ 6) : False := by omega

theorem pairCost (d ell : Nat) (hd : 5 ≤ d) (cap : ell ≤ d)
    (low : d=5 → ell ≤ 3) (mid : d<8 → ell ≤ 4) :
    ell ≤ 3 + (d-5) + (if d ≥ 8 then 2 else 0) := by
  split <;> omega

theorem noHub (L X b : Nat) (lots : 10+X ≤ L)
    (outside : 3*b+3 ≤ X) (cover : 2*L+3 ≤ 22+X+2*b) :
    False := by omega

theorem restrictX (L X : Nat) (lots : 10+X ≤ L)
    (miss : X>0 → 2*L+1 ≤ 22+X) : X≤1 := by omega

theorem uncovered (L X n : Nat) (lots : 10+X ≤ L)
    (reach : n≤9+X) : n<L := by omega

def penalty (d ell : Nat) : Nat := if d=5 ∧ ell=3 then 1 else 0

theorem pointCost (d ell : Nat) (small : 5≤d ∧ d≤6)
    (cap : ell≤4) (low : d=5 → ell≤3) :
    3*(ell*(ell-1)) ≤ 4*ell+20*(d-5)+6*penalty d ell := by
  have h : ell=0 ∨ ell=1 ∨ ell=2 ∨ ell=3 ∨ ell=4 := by omega
  unfold penalty
  rcases h with h|h|h|h|h <;> subst ell <;> split <;> omega

abbrev Degrees := List (Nat × Nat)
def contribution (p : Nat × Nat) := p.2*(p.2-1)
def extra (p : Nat × Nat) := p.1-5
def tight (p : Nat × Nat) := penalty p.1 p.2
def allowed (p : Nat × Nat) := (5≤p.1 ∧ p.1≤6) ∧ p.2≤4 ∧ (p.1=5 → p.2≤3)

theorem totalCost (l : Degrees) (ok : ∀ p ∈ l, allowed p) :
    3*(l.map contribution).sum ≤ 4*(l.map Prod.snd).sum +
      20*(l.map extra).sum + 6*(l.map tight).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons p l ih =>
    have a := ok p (by simp)
    have h := pointCost p.1 p.2 a.1 a.2.1 a.2.2
    have u := ih (fun v hv => ok v (by simp [hv]))
    change 3*(p.2*(p.2-1)+(l.map contribution).sum) ≤
      4*(p.2+(l.map Prod.snd).sum) + 20*(p.1-5+(l.map extra).sum) +
      6*(penalty p.1 p.2+(l.map tight).sum)
    omega

theorem deficit (L X : Nat) (lots : 10+X ≤ L) (small : X≤1)
    (ineq : 6*(L*(L-7)) ≤ 16*L+20*X) : False := by
  by_cases h : X=0
  · have f := Nat.mul_le_mul_left L (show 3 ≤ L-7 by omega)
    omega
  · have f := Nat.mul_le_mul_left L (show 4 ≤ L-7 by omega)
    omega

theorem incidenceBound (E L X : Nat)
    (hand : 2*E+L=280+X)
    (hubCase : E<136 → (∃ b, 3*b+3≤X ∧ 2*L+3≤22+X+2*b) ∨
      (X>0 → 2*L+1≤22+X))
    (counts : E<136 → X≤1 → ∃ l : Degrees,
      (∀ p ∈ l, allowed p) ∧ (l.map Prod.snd).sum=4*L ∧
      (l.map extra).sum=X ∧
      2*(L*(L-7))+2*(l.map tight).sum ≤ (l.map contribution).sum) :
    136 ≤ E := by
  by_cases e : E<136
  · have lots : 10+X ≤ L := by omega
    rcases hubCase e with ⟨b,h,k⟩|miss
    · exact (noHub L X b lots h k).elim
    · have sm := restrictX L X lots miss
      obtain ⟨l,ok,c,d,cover⟩ := counts e sm
      have ht := totalCost l ok
      exact (deficit L X lots sm (by omega)).elim
  · omega

theorem globalTriples (M N : Nat) (mark : 57*136 ≤ M) (cap : M≤3*N) :
    2584≤N ∧ 8398000≤3250*N := by omega

-- Five tests on 56 columns. Write a=7*y+x, with y=7 the extra fibre.
def panels := List.range 5
def columns := List.range 56
def label (t a : Nat) :=
  (a%7 + (if a/7=7 then t*t else t*(a/7)))%7

def eqCount (l : List Nat) (x z : Nat) :=
  (l.filter fun t => label t x == label t z).length
def hit (t x y z : Nat) := label t x != label t y && label t x == label t z
def hitCount (l : List Nat) (x y z : Nat) := (l.filter fun t => hit t x y z).length

theorem balanced : panels.all (fun t =>
    F.all fun r => (columns.filter fun a => label t a == r).length == 8) = true := by
  decide +kernel

theorem collisions : columns.all (fun x => columns.all (fun z =>
    x==z || decide (eqCount panels x z ≤ 2))) = true := by decide +kernel

theorem atMost (x z : Nat) (a : x<56) (b : z<56) (e : x≠z) :
    eqCount panels x z ≤ 2 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp collisions x
    (List.mem_range.mpr a)) z (List.mem_range.mpr b)
  simpa [e] using h

theorem subsetHits (l : List Nat) (x y z : Nat) :
    hitCount l x y z ≤ eqCount l x z := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons t l ih =>
    unfold hitCount eqCount at *
    by_cases h : label t x = label t z
    · simp only [List.filter_cons,beq_iff_eq,h,if_true,List.length_cons]
      split <;> (try simp only [List.length_cons]) <;> omega
    · have u : hit t x y z = false := by simp [hit,h]
      simp only [List.filter_cons, u, Bool.false_eq_true, if_false, beq_iff_eq, if_neg h]
      exact ih

theorem returnHits (l : List Nat) (x y : Nat) :
    hitCount l x y x + eqCount l x y = l.length := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    unfold hitCount eqCount at *
    by_cases k : label t x = label t y
    · have u : hit t x y x = false := by simp [hit,k]
      simp only [List.filter_cons,u, Bool.false_eq_true,if_false,beq_iff_eq,k,if_true,List.length_cons]
      omega
    · have u : hit t x y x = true := by simp [hit,k]
      simp only [List.filter_cons,u, if_true,beq_iff_eq,if_neg k,List.length_cons]
      omega

theorem fiveTest (x y z : Nat) (hx : x<56) (hy : y<56) (hz : z<56) (h : x≠y) :
    3 ≤ hitCount panels x y z ↔ z=x := by
  constructor
  · intro u
    by_cases k : x=z
    · exact k.symm
    · have c := atMost x z hx hz k
      have q := subsetHits panels x y z
      omega
  · intro w
    subst z
    have c := atMost x y hx hy h
    have q := returnHits panels x y
    have len : panels.length=5 := rfl
    omega

theorem pureMiss (t x y z d : Nat) (s : label t y = (label t x+d)%7)
    (r : label t z = (label t y+d)%7) : hit t x y z = false := by
  simp only [hit, Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
  omega

def detected (p : Nat → Nat) (x : Nat) :=
  decide (3 ≤ hitCount panels x (p x) (p (p x)))

theorem permutationDetection (p : Nat → Nat)
    (closed : ∀ x, x<56 → p x < 56) (free : ∀ x, x<56 → x ≠ p x) :
    columns.filter (detected p) = columns.filter (fun x => p (p x) == x) := by
  apply List.filter_congr
  intro x hx
  have h : x<56 := List.mem_range.mp hx
  have w := fiveTest x (p x) (p (p x)) h (closed x h) (closed (p x) (closed x h)) (free x h)
  apply Bool.eq_iff_iff.mpr
  simp [detected,w]

-- A second detector, independent of the five-panel construction.
theorem swapCount (u f : Nat) (binary : f≤1)
    (returns : f=1 → u≥41) (other : f=0 → u≤7) :
    (u≥8 ↔ f=1) := by omega

theorem edgeTally (hits cycles : Nat) (count : hits=2*cycles) :
    hits/2=cycles := by omega

theorem petersenTotal (hits cycles copies : Nat) (doubled : hits=2*cycles)
    (edgeIncidence : cycles=15*copies) :
    hits=30*copies ∧ (copies>0 ↔ hits>0) := by omega

-- Differences of two panel coordinates. The unique repeated value of
-- this difference is attained twice among the eight y values.
def slope (t y : Nat) := if y=7 then t*t else t*y
def diff (t u y : Nat) := (slope t y + 49 - slope u y)%7

theorem twoPanels :
    F.all (fun t => F.all (fun u => t==u ||
    F.all (fun y => ((List.range 8).filter (fun z => diff t u z == diff t u y)).length ==
        (if y==(t+u)%7 then 2 else 1)))) = true := by decide +kernel

theorem forcedShift (h k v : Nat) (a : h<7) (b : k<7) (hv : v<7)
    (repeatVal : (v+h+7-k)%7=v) : h=k := by omega

theorem twoSupports (a b : Nat) (first : a≤14) (second : b≤14) :
    a+b<56 := by omega

theorem simultaneous (q m total : Nat) (bound : 2*q≤56*6) (r : m+q=1540)
    (hits : 4*m ≤ total) : 5488≤total ∧ 1098≤(total+4)/5 := by omega

theorem sevenTotal (q m total : Nat) (bound : 2*q≤56*6) (r : m+q=1540)
    (hits : 6*m ≤ total) : 8232≤total ∧ 1176≤(total+6)/7 := by omega

-- Eight-symbol seed for the simultaneous model. K is the output map.
def Q : List Word := [[0,1,2,3,4,5,6,7],[1,2,0,4,5,6,7,3],[2,0,3,5,6,7,1,4],
  [3,5,7,1,0,2,4,6],[4,7,1,6,2,3,5,0],[5,4,6,0,7,1,3,2],[6,3,4,7,1,0,2,5],[7,6,5,2,3,4,0,1]]
def eight := List.range 8
def tweak (a b : Word) := [a,b,eight,eight,eight,eight,eight]
def I := tweak [2,3,5,6,0,1,4,7] [2,3,0,1,4,5,6,7]
def J := tweak [2,3,4,7,0,1,5,6] [2,3,0,1,4,5,6,7]
def K := tweak [0,1,4,5,2,3,6,7] [0,1,6,7,2,3,4,5]
def invs : Word → Nat
  | [] => 0
  | x::xs => (xs.filter (· < x)).length + invs xs
def bits (l : List Word) := l.map fun w => invs w % 2
def rows := bits Q
def cols := bits (eight.map fun y => Q.map fun q => atN q y)
def invcols := bits (eight.map fun y => Q.map fun q => q.idxOf y)

theorem seed :
    Q.all (fun q => q.isPerm eight) = true ∧
    eight.all (fun i => (Q.map fun q => atN q i).isPerm eight) = true ∧
    rows=[0,0,1,1,0,1,1,0] ∧ cols=[0,0,1,1,1,0,0,1] ∧
    invcols=[1,1,1,1,0,0,0,0] := by decide +kernel

def relative (a b : Word) (x : Nat) := atN b (a.idxOf x)
theorem noIntercalate :
    Q.all (fun a => Q.all fun b => a==b || (eight.all fun x =>
      relative a b (relative a b x) != x)) = true := by decide +kernel

theorem tweaks : (I++J++K).all (fun p =>
    p.isPerm eight && invs p % 2 == 0) = true := by decide +kernel

theorem paritySums : eight.all (fun y =>
    (I.map (fun p => atN rows (atN p y))).sum%2==0 &&
    (J.map (fun p => atN cols (atN p y))).sum%2==0 &&
    (K.map (fun p => atN invcols (p.idxOf y))).sum%2==1) = true := by decide +kernel

-- For two distinct second-coordinate maps, special and ordinary output
-- fibres must either separate, or differ by a symmetry of the slope multiset.
def tailValues (t h : Nat) := (List.range 7).map fun y => (slope t (y+1)+h)%7
theorem noPeriod : F.all (fun t => (List.range 6).all (fun h =>
    !((tailValues t (h+1)).isPerm (tailValues t 0)))) = true := by decide +kernel

theorem swapMajority (f n : Nat) (binary : f≤1) (reports : n≤3)
    (trueMiss : f=1 → 3-n≤1) (falseHit : f=0 → n≤1) :
    (n≥2 ↔ f=1) := by omega

end S856
#print axioms S856.sizes
#print axioms S856.massMoment
#print axioms S856.disjoint
#print axioms S856.normalise
#print axioms S856.floor0
#print axioms S856.narrow0
#print axioms S856.floor1
#print axioms S856.narrow1
#print axioms S856.floor2
#print axioms S856.narrow2
#print axioms S856.shiftSame
#print axioms S856.shiftOpp1
#print axioms S856.shiftOpp3
#print axioms S856.target
#print axioms S856.wordSize
#print axioms S856.sumHead
#print axioms S856.sumTerms
#print axioms S856.chargeWords
#print axioms S856.contradictionWords
#print axioms S856.check0
#print axioms S856.check1
#print axioms S856.check2
#print axioms S856.check3
#print axioms S856.check4
#print axioms S856.rejectFive
#print axioms S856.exceptional
#print axioms S856.orbit7
#print axioms S856.zeroTight
#print axioms S856.equality128
#print axioms S856.pairCost
#print axioms S856.noHub
#print axioms S856.restrictX
#print axioms S856.uncovered
#print axioms S856.pointCost
#print axioms S856.totalCost
#print axioms S856.deficit
#print axioms S856.incidenceBound
#print axioms S856.globalTriples
#print axioms S856.balanced
#print axioms S856.collisions
#print axioms S856.atMost
#print axioms S856.subsetHits
#print axioms S856.returnHits
#print axioms S856.fiveTest
#print axioms S856.pureMiss
#print axioms S856.permutationDetection
#print axioms S856.swapCount
#print axioms S856.edgeTally
#print axioms S856.petersenTotal
#print axioms S856.twoPanels
#print axioms S856.forcedShift
#print axioms S856.twoSupports
#print axioms S856.simultaneous
#print axioms S856.sevenTotal
#print axioms S856.seed
#print axioms S856.noIntercalate
#print axioms S856.tweaks
#print axioms S856.paritySums
#print axioms S856.noPeriod
#print axioms S856.swapMajority
