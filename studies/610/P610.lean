import Std

/- Study 610 • labelled extension equations, arithmetic and integral projection.
The Labelling interface below separates the finite counting argument from
the isomorphism catalogue. The catalogue is checked by check.py. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace S610
namespace Counting
variable {V U : Type}
def total (l : List V) (w : V → Int) : Int := (l.map w).sum
theorem constant (l : List V) (k : Int) : total l (fun _ => k) = l.length * k := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    change k + total l (fun _ => k) = _
    rw [ih]; simp [Int.add_mul, Int.add_comm]
theorem split (l : List V) (f g : V → Int) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    change f x + g x + total l _ = (f x + total l f) + (g x + total l g)
    rw [ih]; omega
theorem diff (l : List V) (f g : V → Int) :
    total l (fun x => f x - g x) = total l f - total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    change f x - g x + total l _ = (f x + total l f) - (g x + total l g)
    rw [ih]; omega
theorem agree (l : List V) (f g : V → Int) (h : ∀ x ∈ l, f x = g x) :
    total l f = total l g := by
  unfold total; rw [List.map_congr_left h]
theorem swap (l : List V) (m : List U) (w : V → U → Int) :
    total l (fun x => total m (w x)) = total m (fun y => total l (fun x => w x y)) := by
  induction l with
  | nil => change 0 = total m (fun _ => 0); rw [constant]; simp
  | cons x l ih =>
    change total m (w x) + total l _ = total m (fun y => w x y + total l (fun z => w z y))
    rw [ih, split]
structure Moore (V : Type) where
  vs : List V
  full : ∀ x, x ∈ vs
  once : vs.Nodup
  size : vs.length = 3250
  edge : V → V → Int
  bit : ∀ u v, edge u v = 0 ∨ edge u v = 1
  sym : ∀ u v, edge u v = edge v u
  simple : ∀ u, edge u u = 0
  regular : ∀ u, total vs (edge u) = 57
  common : ∀ u v, u ≠ v → total vs (fun x => edge u x * edge v x) = 1 - edge u v
variable (G : Moore V)
def outside (old : List V) (w : V → Int) := total G.vs w - total old w
theorem free (old : List V) :
    outside G old (fun _ => 1) = 3250 - old.length := by
  simp [outside,constant,G.size]
theorem single (old : List V) (u : V) :
    outside G old (G.edge u) = 57 - total old (G.edge u) := by
  simp [outside,G.regular]
theorem pair (old : List V) (u v : V) (ne : u ≠ v) (far : G.edge u v = 0)
    (clear : ∀ x ∈ old, G.edge u x * G.edge v x = 0) :
    outside G old (fun x => G.edge u x * G.edge v x) = 1 := by
  unfold outside; rw [G.common u v ne,far,agree old _ (fun _ => 0) clear,constant]; simp
theorem disjoint (u v : V) (ne : u ≠ v) (adj : G.edge u v = 1) :
    total G.vs (fun x => G.edge u x * G.edge v x) = 0 := by
  rw [G.common u v ne,adj]; decide
theorem partition (parents : List U) (kids : List V) (w : U → V → Int)
    (k : Int) (mass : ∀ u ∈ parents, total kids (w u) = k) :
    total kids (fun j => total parents (fun i => w i j)) = parents.length * k := by
  rw [← swap,agree parents _ (fun _ => k) mass, constant]
theorem subtract (parents : List U) (t : V) (extras : List V) (w : U → V → Int)
    (k : Int) (mass : ∀ u ∈ parents, total (t::extras) (w u) = k) :
    total parents (fun i => w i t) =
    parents.length * k - total extras (fun j => total parents (fun i => w i j)) := by
  have h := partition parents (t::extras) w k mass
  change total parents (fun i => w i t) + total extras _ = _ at h
  omega
end Counting

def T : Int := 266266000
structure Region (p a b c d e f : Int) : Prop where
  p0 : 0 ≤ p
  ac : c ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  d0 : 0 ≤ d
  e0 : 0 ≤ e
  f0 : 0 ≤ f
  pc : 20*p + 3*c ≤ 20*T
  be : 2*b + 4*e ≤ 795*T + 15*p
  ax : 3*(a-c) ≤ 1060*T + 20*p
  dp : d ≤ 1560*T + 60*p
  fp : 4*f ≤ 3120*T + 120*p + 9*c
  ad : 9*a + 2*d ≤ 3240*T
variable {p a b c d e f : Int}
theorem bounds (h : Region p a b c d e f) :
    p ≤ T ∧ a ≤ 360*T ∧ 2*b ≤ 810*T ∧ 3*c ≤ 20*T ∧ d ≤ 1620*T ∧
    4*e ≤ 810*T ∧ f ≤ 810*T := by
  cases h; unfold T at *; omega
theorem lift (h : Region p a b c d e f) :
    2*b + 4*e - 795*T ≤ 15*p ∧ 3*a - 3*c - 1060*T ≤ 20*p ∧
    d - 1560*T ≤ 60*p ∧ 4*f - 9*c - 3120*T ≤ 120*p ∧ f - 795*T ≤ 15*p := by
  cases h; unfold T at *; omega
theorem zero (h : Region 0 a b c d e f) :
    a ≤ 95855759999 ∧ f ≤ 211681469998 ∧ c ≤ 1775106666 ∧
    b+2*e ≤ 105840735000 ∧ d ≤ 415374960000 := by
  cases h; unfold T at *; omega
theorem saturation (h : Region p a b c d e f) (ha : a = 360*T) :
    d = 0 ∧ 3*c = 20*(T-p) ∧ p%3 = 1 ∧ 0 < p := by
  cases h; unfold T at *; omega
theorem every (k : Int) (l : 0 ≤ k) (u : k ≤ T) : Region k 0 0 0 0 0 0 := by
  constructor <;> unfold T at * <;> omega
def lower (p a f : Int) := max 0 (max (a - (1060*T+20*p)/3) (-((3120*T+120*p-4*f)/9)))
def upper (p a : Int) := min a ((20*T-20*p)/3)
def rest (p a b d e f : Int) := 0 ≤ p ∧ 0 ≤ b ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧
  2*b + 4*e ≤ 795*T + 15*p ∧ d ≤ 1560*T + 60*p ∧ 9*a + 2*d ≤ 3240*T
theorem fiber : Region p a b c d e f ↔ rest p a b d e f ∧ lower p a f ≤ c ∧ c ≤ upper p a := by
  unfold rest lower upper
  constructor
  · intro h; cases h; unfold T at *; omega
  · intro h; constructor <;> unfold T at * <;> omega
theorem project : (∃ c, Region p a b c d e f) ↔ rest p a b d e f ∧ lower p a f ≤ upper p a := by
  constructor
  · rintro ⟨i,h⟩; obtain ⟨r,l,u⟩ := fiber.mp h; exact ⟨r,Int.le_trans l u⟩
  · rintro ⟨r,h⟩; exact ⟨_,fiber.mpr ⟨r,Int.le_refl _,h⟩⟩
theorem roundA (h : Region p a b c d e f) :
    a ≤ 360*T - (if (T-p)%3 = 0 then 0 else 1) := by
  cases h; unfold T at *; split <;> omega
theorem roundF (h : Region p a b c d e f) :
    f ≤ 795*T+15*p-((20*(T-p))%3) := by
  have aux : 3*c ≤ 3*(20*(T-p)/3) := by have := h.pc; omega
  have n : (20*(T-p))%3=0 ∨ (20*(T-p))%3=1 ∨ (20*(T-p))%3=2 := by omega
  have := h.fp; rcases n with n|n|n <;> omega
theorem attainA (l : 0 ≤ p) (u : p ≤ T) :
    Region p (360*T - (if (T-p)%3=0 then 0 else 1)) 0 ((20*(T-p))/3) 0 0 0 := by
  unfold T at *; split
  · have h : 20*(266266000-p)%3=0 := by omega
    constructor <;> (try unfold T) <;> omega
  · constructor <;> (try unfold T) <;> omega
theorem attainF (l : 0 ≤ p) (u : p ≤ T) :
    Region p ((20*(T-p))/3) 0 ((20*(T-p))/3) 0 0 (795*T+15*p-(20*(T-p))%3) := by
  unfold T at *; constructor <;> (try unfold T) <;> omega
theorem minimalP : Region 1 95855760000 0 1775106660 0 0 0 := by
  constructor <;> decide
theorem pzero : Region 0 95855759999 0 1775106666 0 0 211681469998 := by
  constructor <;> decide
theorem monotoneA {a' : Int} (h : Region p a b c d e f) (u : c ≤ a') (v : a' ≤ a) :
    Region p a' b c d e f := by cases h; constructor <;> omega
def debt (w z : Int) := min w 0 * z
theorem loss (v z w : Int) (h0 : 0 ≤ v) (h : 6*v ≤ z) :
    debt w z ≤ 6*(w*v) := by
  unfold debt
  by_cases k : w ≤ 0
  · rw [Int.min_eq_left k, ← Int.mul_assoc, Int.mul_comm (6:Int), Int.mul_assoc]
    exact Int.mul_le_mul_of_nonpos_left k h
  · rw [Int.min_eq_right (by omega), Int.zero_mul]
    exact Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) h0)
theorem box (h : Region p a b c d e f) (k i j l m n r s : Int)
    (pass : 0 ≤ 6*k + debt i (6*T) + debt j (2160*T) + debt l (2430*T)
    + debt m (40*T) + debt n (9720*T) + debt r (1215*T) + debt s (4860*T)) :
    0 ≤ k+i*p+j*(a-c)+l*b+m*c+n*d+r*e+s*f := by
  obtain ⟨ub,ua,uc,ud,ue,uf,ug⟩ := bounds h
  have t1 := loss _ (6*T) i h.p0 (by omega)
  have t2 := loss (a-c) (2160*T) j (by have := h.ac; omega) (by have := h.c0; omega)
  have t3 := loss _ (2430*T) l h.b0 (by omega)
  have t4 := loss _ (40*T) m h.c0 (by omega)
  have t5 := loss _ (9720*T) n h.d0 (by omega)
  have t6 := loss _ (1215*T) r h.e0 (by omega)
  have t7 := loss _ (4860*T) s h.f0 (by omega)
  omega
def floorP (a b c d e f : Int) :=
  max 0 (max (-((795*T-2*b-4*e)/15)) (max (-((1060*T-3*a+3*c)/20))
    (max (-((1560*T-d)/60)) (-((3120*T+9*c-4*f)/120)))))
def capP (c : Int) := (20*T-3*c)/20
def fixed (a b c d e f : Int) :=
  0 ≤ c ∧ c ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧ 9*a + 2*d ≤ 3240*T
theorem inverse : Region p a b c d e f ↔
    fixed a b c d e f ∧ floorP a b c d e f ≤ p ∧ p ≤ capP c := by
  unfold fixed floorP capP
  constructor
  · intro h; cases h; unfold T at *; omega
  · intro h; constructor <;> (try unfold T at *) <;> omega
theorem interval (h : Region p a b c d e f) :
    Region (floorP a b c d e f) a b c d e f ∧ Region (capP c) a b c d e f := by
  obtain ⟨r,l,u⟩ := inverse.mp h
  exact ⟨inverse.mpr ⟨r,Int.le_refl _, Int.le_trans l u⟩,inverse.mpr ⟨r,Int.le_trans l u,Int.le_refl _⟩⟩
theorem noZero (h : Region p a b c d e f) :
    (¬Region 0 a b c d e f) ↔
     795*T < 2*b+4*e ∨ 1060*T < 3*(a-c) ∨ 1560*T < d ∨ 3120*T+9*c < 4*f := by
  constructor
  · intro hz; apply Classical.byContradiction; intro hn
    apply hz; cases h; constructor <;> omega
  · intro hn hz; cases hz; omega
theorem force (h : Region p a b c d e f)
    (k : 795*T < 2*b+4*e ∨ 1060*T < 3*(a-c) ∨ 1560*T < d ∨ 3120*T+9*c < 4*f) :
    0 < p := by
  have i := (noZero h).mpr k
  have j := h.p0
  by_cases w : p = 0
  · subst p; contradiction
  · omega
theorem nearA (h : Region p a b c d e f) (s : Int) (k : 360*T - s ≤ a) :
    2*d ≤ 9*s ∧ 20*(T-p)-3*s ≤ 3*c ∧ 3*c ≤ 20*(T-p) := by
  cases h; omega
theorem nearF (h : Region p a b c d e f) (s : Int) (k : 795*T + 15*p - s ≤ f) :
    0 ≤ 20*(T-p)-3*c ∧ 3*(20*(T-p)-3*c) ≤ 4*s := by
  cases h; omega
theorem joint (l : 0 ≤ p) (u : p ≤ T) :
    Region p (360*T - (if (T-p)%3=0 then 0 else 1)) 0 ((20*(T-p))/3) 0 0
      (795*T+15*p-(20*(T-p))%3) := by
  have x := attainA l u
  have y := attainF l u
  exact ⟨x.p0,x.ac,x.b0,x.c0,x.d0,x.e0,y.f0,x.pc,x.be,x.ax,x.dp,y.fp,x.ad⟩
def slacks (p a b c d e f : Int) : List Int :=
  [p,a-c,b,c,d,e,f,20*T-20*p-3*c,795*T+15*p-2*b-4*e,1060*T+20*p-3*a+3*c,
   1560*T+60*p-d,3120*T+120*p+9*c-4*f,3240*T-9*a-2*d]
theorem strict0 : let w := slacks (-26626600) (532532000) (266266000) (266266000) (266266000) (266266000) (266266000)
    w[0]! < 0 ∧ (w.eraseIdx 0).all (fun t => decide (0 < t)) = true := by decide
theorem strict1 : let w := slacks (106506400) (213012800) (266266000) (266266000) (266266000) (266266000) (266266000)
    w[1]! < 0 ∧ (w.eraseIdx 1).all (fun t => decide (0 < t)) = true := by decide
theorem strict2 : let w := slacks (106506400) (532532000) (-26626600) (266266000) (266266000) (266266000) (266266000)
    w[2]! < 0 ∧ (w.eraseIdx 2).all (fun t => decide (0 < t)) = true := by decide
theorem strict3 : let w := slacks (106506400) (532532000) (266266000) (-26626600) (266266000) (266266000) (266266000)
    w[3]! < 0 ∧ (w.eraseIdx 3).all (fun t => decide (0 < t)) = true := by decide
theorem strict4 : let w := slacks (106506400) (532532000) (266266000) (266266000) (-26626600) (266266000) (266266000)
    w[4]! < 0 ∧ (w.eraseIdx 4).all (fun t => decide (0 < t)) = true := by decide
theorem strict5 : let w := slacks (106506400) (532532000) (266266000) (266266000) (266266000) (-26626600) (266266000)
    w[5]! < 0 ∧ (w.eraseIdx 5).all (fun t => decide (0 < t)) = true := by decide
theorem strict6 : let w := slacks (106506400) (532532000) (266266000) (266266000) (266266000) (266266000) (-26626600)
    w[6]! < 0 ∧ (w.eraseIdx 6).all (fun t => decide (0 < t)) = true := by decide
theorem strict7 : let w := slacks (239639400) (532532000) (266266000) (266266000) (266266000) (266266000) (266266000)
    w[7]! < 0 ∧ (w.eraseIdx 7).all (fun t => decide (0 < t)) = true := by decide
theorem strict8 : let w := slacks (106506400) (532532000) (107837730000) (266266000) (266266000) (266266000) (266266000)
    w[8]! < 0 ∧ (w.eraseIdx 8).all (fun t => decide (0 < t)) = true := by decide
theorem strict9 : let w := slacks (26626600) (94790696000) (266266000) (266266000) (266266000) (266266000) (266266000)
    w[9]! < 0 ∧ (w.eraseIdx 9).all (fun t => decide (0 < t)) = true := by decide
theorem strict10 : let w := slacks (26626600) (532532000) (266266000) (266266000) (418037620000) (266266000) (266266000)
    w[10]! < 0 ∧ (w.eraseIdx 10).all (fun t => decide (0 < t)) = true := by decide
theorem strict11 : let w := slacks (26626600) (532532000) (266266000) (266266000) (266266000) (266266000) (213012800000)
    w[11]! < 0 ∧ (w.eraseIdx 11).all (fun t => decide (0 < t)) = true := by decide
theorem strict12 : let w := slacks (239639400) (532532000) (266266000) (133133000) (429487058000) (266266000) (266266000)
    w[12]! < 0 ∧ (w.eraseIdx 12).all (fun t => decide (0 < t)) = true := by decide
structure Census (L : Nat → Int) (p a b c d e f : Int) : Prop where
  nn : ∀ i, i < 56 → 0 ≤ L i
  eq0 : L 0 = (120)*p
  eq1 : L 1 = (18)*a
  eq2 : L 2 = (18)*c
  eq3 : L 3 = 1 * L 1 - L 2
  eq4 : L 4 = (16)*b
  eq5 : L 5 = (4)*d
  eq6 : L 6 = (16)*e
  eq7 : L 7 = (8)*f
  eq8 : L 8 = 1
  eq9 : L 9 = 3250 * L 8
  eq10 : L 10 = 57 * L 9
  eq11 : L 11 = 3249 * L 9 - L 10
  eq12 : L 12 = 1 * L 11
  eq13 : L 13 = 57 * L 11 - L 12
  eq14 : L 14 = 3248 * L 11 - L 13 - L 12 - L 13
  eq15 : L 15 = 55 * L 12
  eq16 : L 16 = 1 * L 14 - L 15
  eq17 : L 17 = 1 * L 16
  eq18 : L 18 = 1 * L 17
  eq19 : L 19 = 1 * L 18
  eq20 : L 20 = 1 * L 19
  eq21 : L 21 = 1 * L 20
  eq22 : L 22 = 1 * L 21 - L 0
  eq23 : L 23 = 1 * L 22
  eq24 : L 24 = 1 * L 23
  eq25 : L 25 = 1 * L 24 - L 2
  eq26 : L 26 = 57 * L 14 - L 16 - L 15 - L 16
  eq27 : L 27 = 1 * L 16
  eq28 : L 28 = 1 * L 26 - L 27
  eq29 : L 29 = 1 * L 17
  eq30 : L 30 = 1 * L 28 - L 29
  eq31 : L 31 = 1 * L 30
  eq32 : L 32 = 1 * L 31
  eq33 : L 33 = 1 * L 32
  eq34 : L 34 = 1 * L 33 - L 22
  eq35 : L 35 = 1 * L 34
  eq36 : L 36 = 1 * L 35 - L 4
  eq37 : L 37 = 1 * L 36 - L 6 - L 6
  eq38 : L 38 = 1 * L 33
  eq39 : L 39 = 1 * L 38
  eq40 : L 40 = 1 * L 39 - L 1
  eq41 : L 41 = 1 * L 40 - L 25
  eq42 : L 42 = 1 * L 31
  eq43 : L 43 = 1 * L 42
  eq44 : L 44 = 1 * L 43 - L 22
  eq45 : L 45 = 1 * L 44
  eq46 : L 46 = 1 * L 45
  eq47 : L 47 = 1 * L 22
  eq48 : L 48 = 1 * L 47
  eq49 : L 49 = 1 * L 48
  eq50 : L 50 = 1 * L 46 - L 5 - L 49
  eq51 : L 51 = 1 * L 44
  eq52 : L 52 = 1 * L 51
  eq53 : L 53 = 1 * L 52 - L 7 - L 25
  eq54 : L 54 = 1 * L 39 - L 1
  eq55 : L 55 = 1 * L 54 - L 5
variable {L : Nat → Int} (H : Census L p a b c d e f)
include H
theorem row0 : L 0 = (120)*p := by
  have := H.eq0
  omega
theorem row1 : L 1 = (18)*a := by
  have := H.eq1
  omega
theorem row2 : L 2 = (18)*c := by
  have := H.eq2
  omega
theorem row3 : L 3 = (18)*a + (-18)*c := by
  have := H.eq3
  have x1 := row1 H
  have x2 := row2 H
  omega
theorem row4 : L 4 = (16)*b := by
  have := H.eq4
  omega
theorem row5 : L 5 = (4)*d := by
  have := H.eq5
  omega
theorem row6 : L 6 = (16)*e := by
  have := H.eq6
  omega
theorem row7 : L 7 = (8)*f := by
  have := H.eq7
  omega
theorem row8 : L 8 = 1 := by
  have := H.eq8
  omega
theorem row9 : L 9 = 3250 := by
  have := H.eq9
  have x8 := row8 H
  omega
theorem row10 : L 10 = 185250 := by
  have := H.eq10
  have x9 := row9 H
  omega
theorem row11 : L 11 = 10374000 := by
  have := H.eq11
  have x9 := row9 H
  have x10 := row10 H
  omega
theorem row12 : L 12 = 10374000 := by
  have := H.eq12
  have x11 := row11 H
  omega
theorem row13 : L 13 = 580944000 := by
  have := H.eq13
  have x11 := row11 H
  have x12 := row12 H
  omega
theorem row14 : L 14 = 32522490000 := by
  have := H.eq14
  have x11 := row11 H
  have x12 := row12 H
  have x13 := row13 H
  omega
theorem row15 : L 15 = 570570000 := by
  have := H.eq15
  have x12 := row12 H
  omega
theorem row16 : L 16 = 31951920000 := by
  have := H.eq16
  have x14 := row14 H
  have x15 := row15 H
  omega
theorem row17 : L 17 = 31951920000 := by
  have := H.eq17
  have x16 := row16 H
  omega
theorem row18 : L 18 = 31951920000 := by
  have := H.eq18
  have x17 := row17 H
  omega
theorem row19 : L 19 = 31951920000 := by
  have := H.eq19
  have x18 := row18 H
  omega
theorem row20 : L 20 = 31951920000 := by
  have := H.eq20
  have x19 := row19 H
  omega
theorem row21 : L 21 = 31951920000 := by
  have := H.eq21
  have x20 := row20 H
  omega
theorem row22 : L 22 = 31951920000 + (-120)*p := by
  have := H.eq22
  have x0 := row0 H
  have x21 := row21 H
  omega
theorem row23 : L 23 = 31951920000 + (-120)*p := by
  have := H.eq23
  have x22 := row22 H
  omega
theorem row24 : L 24 = 31951920000 + (-120)*p := by
  have := H.eq24
  have x23 := row23 H
  omega
theorem row25 : L 25 = 31951920000 + (-120)*p + (-18)*c := by
  have := H.eq25
  have x2 := row2 H
  have x24 := row24 H
  omega
theorem row26 : L 26 = 1789307520000 := by
  have := H.eq26
  have x14 := row14 H
  have x15 := row15 H
  have x16 := row16 H
  omega
theorem row27 : L 27 = 31951920000 := by
  have := H.eq27
  have x16 := row16 H
  omega
theorem row28 : L 28 = 1757355600000 := by
  have := H.eq28
  have x26 := row26 H
  have x27 := row27 H
  omega
theorem row29 : L 29 = 31951920000 := by
  have := H.eq29
  have x17 := row17 H
  omega
theorem row30 : L 30 = 1725403680000 := by
  have := H.eq30
  have x28 := row28 H
  have x29 := row29 H
  omega
theorem row31 : L 31 = 1725403680000 := by
  have := H.eq31
  have x30 := row30 H
  omega
theorem row32 : L 32 = 1725403680000 := by
  have := H.eq32
  have x31 := row31 H
  omega
theorem row33 : L 33 = 1725403680000 := by
  have := H.eq33
  have x32 := row32 H
  omega
theorem row34 : L 34 = 1693451760000 + (120)*p := by
  have := H.eq34
  have x22 := row22 H
  have x33 := row33 H
  omega
theorem row35 : L 35 = 1693451760000 + (120)*p := by
  have := H.eq35
  have x34 := row34 H
  omega
theorem row36 : L 36 = 1693451760000 + (120)*p + (-16)*b := by
  have := H.eq36
  have x4 := row4 H
  have x35 := row35 H
  omega
theorem row37 : L 37 = 1693451760000 + (120)*p + (-16)*b + (-32)*e := by
  have := H.eq37
  have x6 := row6 H
  have x36 := row36 H
  omega
theorem row38 : L 38 = 1725403680000 := by
  have := H.eq38
  have x33 := row33 H
  omega
theorem row39 : L 39 = 1725403680000 := by
  have := H.eq39
  have x38 := row38 H
  omega
theorem row40 : L 40 = 1725403680000 + (-18)*a := by
  have := H.eq40
  have x1 := row1 H
  have x39 := row39 H
  omega
theorem row41 : L 41 = 1693451760000 + (120)*p + (-18)*a + (18)*c := by
  have := H.eq41
  have x25 := row25 H
  have x40 := row40 H
  omega
theorem row42 : L 42 = 1725403680000 := by
  have := H.eq42
  have x31 := row31 H
  omega
theorem row43 : L 43 = 1725403680000 := by
  have := H.eq43
  have x42 := row42 H
  omega
theorem row44 : L 44 = 1693451760000 + (120)*p := by
  have := H.eq44
  have x22 := row22 H
  have x43 := row43 H
  omega
theorem row45 : L 45 = 1693451760000 + (120)*p := by
  have := H.eq45
  have x44 := row44 H
  omega
theorem row46 : L 46 = 1693451760000 + (120)*p := by
  have := H.eq46
  have x45 := row45 H
  omega
theorem row47 : L 47 = 31951920000 + (-120)*p := by
  have := H.eq47
  have x22 := row22 H
  omega
theorem row48 : L 48 = 31951920000 + (-120)*p := by
  have := H.eq48
  have x47 := row47 H
  omega
theorem row49 : L 49 = 31951920000 + (-120)*p := by
  have := H.eq49
  have x48 := row48 H
  omega
theorem row50 : L 50 = 1661499840000 + (240)*p + (-4)*d := by
  have := H.eq50
  have x5 := row5 H
  have x46 := row46 H
  have x49 := row49 H
  omega
theorem row51 : L 51 = 1693451760000 + (120)*p := by
  have := H.eq51
  have x44 := row44 H
  omega
theorem row52 : L 52 = 1693451760000 + (120)*p := by
  have := H.eq52
  have x51 := row51 H
  omega
theorem row53 : L 53 = 1661499840000 + (240)*p + (18)*c + (-8)*f := by
  have := H.eq53
  have x7 := row7 H
  have x25 := row25 H
  have x52 := row52 H
  omega
theorem row54 : L 54 = 1725403680000 + (-18)*a := by
  have := H.eq54
  have x1 := row1 H
  have x39 := row39 H
  omega
theorem row55 : L 55 = 1725403680000 + (-18)*a + (-4)*d := by
  have := H.eq55
  have x5 := row5 H
  have x54 := row54 H
  omega
theorem certificate : Region p a b c d e f := by
  constructor
  · have x := row0 H; have y := H.nn 0 (by decide); try unfold T
    omega
  · have x := row3 H; have y := H.nn 3 (by decide); try unfold T
    omega
  · have x := row4 H; have y := H.nn 4 (by decide); try unfold T
    omega
  · have x := row2 H; have y := H.nn 2 (by decide); try unfold T
    omega
  · have x := row5 H; have y := H.nn 5 (by decide); try unfold T
    omega
  · have x := row6 H; have y := H.nn 6 (by decide); try unfold T
    omega
  · have x := row7 H; have y := H.nn 7 (by decide); try unfold T
    omega
  · have x := row25 H; have y := H.nn 25 (by decide); try unfold T
    omega
  · have x := row37 H; have y := H.nn 37 (by decide); try unfold T
    omega
  · have x := row41 H; have y := H.nn 41 (by decide); try unfold T
    omega
  · have x := row50 H; have y := H.nn 50 (by decide); try unfold T
    omega
  · have x := row53 H; have y := H.nn 53 (by decide); try unfold T
    omega
  · have x := row55 H; have y := H.nn 55 (by decide); try unfold T
    omega
theorem positive (h : a = 95855760000) : 0 < p := (saturation (certificate H) h).2.2.2
omit H in
theorem exactProjection : (∃ c, Region p a b c d e f) ↔ rest p a b d e f ∧ lower p a f ≤ upper p a := project
section
omit H
theorem special0 (h : Region p a b c d e f) : 0 ≤ 5325320000 + (-20)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special1 (h : Region p a b c d e f) : 0 ≤ 95855760000 + (-1)*(a-c) + (-1)*c := by
  cases h; unfold T at *; omega
theorem special2 (h : Region p a b c d e f) : 0 ≤ 211681470000 + (15)*p + (-2)*b + (-4)*e := by
  cases h; unfold T at *; omega
theorem special3 (h : Region p a b c d e f) : 0 ≤ 211681470000 + (15)*p + (-2)*b + (-2)*e := by
  cases h; unfold T at *; omega
theorem special4 (h : Region p a b c d e f) : 0 ≤ 211681470000 + (15)*p + (-2)*b := by
  cases h; unfold T at *; omega
theorem special5 (h : Region p a b c d e f) : 0 ≤ 211681470000 + (15)*p + (-1)*f := by
  cases h; unfold T at *; omega
theorem special6 (h : Region p a b c d e f) : 0 ≤ 282241960000 + (20)*p + (-3)*(a-c) := by
  cases h; unfold T at *; omega
theorem special7 (h : Region p a b c d e f) : 0 ≤ 415374960000 + (60)*p + (-1)*d := by
  cases h; unfold T at *; omega
theorem special8 (h : Region p a b c d e f) : 0 ≤ 423362940000 + (30)*p + (-1)*d := by
  cases h; unfold T at *; omega
theorem special9 (h : Region p a b c d e f) : 0 ≤ 830749920000 + (120)*p + (9)*c + (-4)*f := by
  cases h; unfold T at *; omega
theorem special10 (h : Region p a b c d e f) : 0 ≤ 862701840000 + (-9)*(a-c) + (-9)*c + (-2)*d := by
  cases h; unfold T at *; omega
theorem special11 (h : Region p a b c d e f) : 0 ≤ 1086365280000 + (-4080)*p + (-1)*c := by
  cases h; unfold T at *; omega
theorem special12 (h : Region p a b c d e f) : 0 ≤ 4617052440000 + (-17340)*p + (-1)*c := by
  cases h; unfold T at *; omega
theorem special13 (h : Region p a b c d e f) : 0 ≤ 4707582880000 + (-17680)*p + (-1)*c := by
  cases h; unfold T at *; omega
theorem special14 (h : Region p a b c d e f) : 0 ≤ 4893969080000 + (-18380)*p + (-1)*c := by
  cases h; unfold T at *; omega
theorem special15 (h : Region p a b c d e f) : 0 ≤ 5292036750000 + (375)*p + (-50)*b + (2)*e := by
  cases h; unfold T at *; omega
theorem special16 (h : Region p a b c d e f) : 0 ≤ 5503718220000 + (390)*p + (-52)*b + (1)*e := by
  cases h; unfold T at *; omega
theorem special17 (h : Region p a b c d e f) : 0 ≤ 6651324680000 + (-24980)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special18 (h : Region p a b c d e f) : 0 ≤ 7066699640000 + (-26540)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special19 (h : Region p a b c d e f) : 0 ≤ 13845832000000 + (-52000)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special20 (h : Region p a b c d e f) : 0 ≤ 14383689320000 + (-20)*p + (-150)*(a-c) + (-153)*c := by
  cases h; unfold T at *; omega
theorem special21 (h : Region p a b c d e f) : 0 ≤ 14399665280000 + (-54080)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special22 (h : Region p a b c d e f) : 0 ≤ 14404990600000 + (-54100)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special23 (h : Region p a b c d e f) : 0 ≤ 14671256600000 + (-20)*p + (-153)*(a-c) + (-156)*c := by
  cases h; unfold T at *; omega
theorem special24 (h : Region p a b c d e f) : 0 ≤ 14958823880000 + (-20)*p + (-156)*(a-c) + (-159)*c := by
  cases h; unfold T at *; omega
theorem special25 (h : Region p a b c d e f) : 0 ≤ 21567546000000 + (-225)*(a-c) + (-225)*c + (1)*d := by
  cases h; unfold T at *; omega
theorem special26 (h : Region p a b c d e f) : 0 ≤ 22430247840000 + (-234)*(a-c) + (-234)*c + (1)*d := by
  cases h; unfold T at *; omega
theorem special27 (h : Region p a b c d e f) : 0 ≤ 56182658532000 + (3)*p + (-521)*b := by
  cases h; unfold T at *; omega
theorem special28 (h : Region p a b c d e f) : 0 ≤ 551430229350000 + (39075)*p + (-5210)*b + (-4)*e := by
  cases h; unfold T at *; omega
theorem special29 (h : Region p a b c d e f) : 0 ≤ 749107439080000 + (20)*p + (-7815)*(a-c) + (-7812)*c := by
  cases h; unfold T at *; omega
theorem special30 (h : Region p a b c d e f) : 0 ≤ 1302093993200000 + (-4890200)*p + (-1)*c := by
  cases h; unfold T at *; omega
theorem special31 (h : Region p a b c d e f) : 0 ≤ 2247322317240000 + (60)*p + (-23445)*(a-c) + (-23436)*c + (-2)*d := by
  cases h; unfold T at *; omega
theorem special32 (h : Region p a b c d e f) : 0 ≤ 3066899715880000 + (-11518180)*p + (-1)*c := by
  cases h; unfold T at *; omega
theorem special33 (h : Region p a b c d e f) : 0 ≤ 4246868145520000 + (-15949720)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special34 (h : Region p a b c d e f) : 0 ≤ 6131440315000000 + (-23027500)*p + (-1)*c := by
  cases h; unfold T at *; omega
theorem special35 (h : Region p a b c d e f) : 0 ≤ 8650045083680000 + (-32486480)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special36 (h : Region p a b c d e f) : 0 ≤ 8843407452880000 + (-33212680)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special37 (h : Region p a b c d e f) : 0 ≤ 9189965965180000 + (-34514230)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special38 (h : Region p a b c d e f) : 0 ≤ 18754727951960000 + (-70436060)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special39 (h : Region p a b c d e f) : 0 ≤ 19115422526200000 + (-71790700)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special40 (h : Region p a b c d e f) : 0 ≤ 38216434736480000 + (-143527280)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special41 (h : Region p a b c d e f) : 0 ≤ 38230562810440000 + (-143580340)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special42 (h : Region p a b c d e f) : 0 ≤ 38950817665760000 + (-146285360)*p + (-3)*c := by
  cases h; unfold T at *; omega
theorem special43 (h : Region p a b c d e f) : 0 ≤ 4152165877789930000 + (-15594052105)*p + (-3)*c := by
  cases h; unfold T at *; omega
end

open Counting
#print axioms constant
#print axioms split
#print axioms diff
#print axioms agree
#print axioms swap
#print axioms free
#print axioms single
#print axioms pair
#print axioms disjoint
#print axioms partition
#print axioms subtract
#print axioms bounds
#print axioms lift
#print axioms zero
#print axioms saturation
#print axioms every
#print axioms fiber
#print axioms project
#print axioms roundA
#print axioms roundF
#print axioms attainA
#print axioms attainF
#print axioms minimalP
#print axioms pzero
#print axioms monotoneA
#print axioms loss
#print axioms box
#print axioms inverse
#print axioms interval
#print axioms noZero
#print axioms force
#print axioms nearA
#print axioms nearF
#print axioms joint
#print axioms strict0
#print axioms strict1
#print axioms strict2
#print axioms strict3
#print axioms strict4
#print axioms strict5
#print axioms strict6
#print axioms strict7
#print axioms strict8
#print axioms strict9
#print axioms strict10
#print axioms strict11
#print axioms strict12
#print axioms row0
#print axioms row1
#print axioms row2
#print axioms row3
#print axioms row4
#print axioms row5
#print axioms row6
#print axioms row7
#print axioms row8
#print axioms row9
#print axioms row10
#print axioms row11
#print axioms row12
#print axioms row13
#print axioms row14
#print axioms row15
#print axioms row16
#print axioms row17
#print axioms row18
#print axioms row19
#print axioms row20
#print axioms row21
#print axioms row22
#print axioms row23
#print axioms row24
#print axioms row25
#print axioms row26
#print axioms row27
#print axioms row28
#print axioms row29
#print axioms row30
#print axioms row31
#print axioms row32
#print axioms row33
#print axioms row34
#print axioms row35
#print axioms row36
#print axioms row37
#print axioms row38
#print axioms row39
#print axioms row40
#print axioms row41
#print axioms row42
#print axioms row43
#print axioms row44
#print axioms row45
#print axioms row46
#print axioms row47
#print axioms row48
#print axioms row49
#print axioms row50
#print axioms row51
#print axioms row52
#print axioms row53
#print axioms row54
#print axioms row55
#print axioms certificate
#print axioms positive
#print axioms exactProjection
#print axioms special0
#print axioms special1
#print axioms special2
#print axioms special3
#print axioms special4
#print axioms special5
#print axioms special6
#print axioms special7
#print axioms special8
#print axioms special9
#print axioms special10
#print axioms special11
#print axioms special12
#print axioms special13
#print axioms special14
#print axioms special15
#print axioms special16
#print axioms special17
#print axioms special18
#print axioms special19
#print axioms special20
#print axioms special21
#print axioms special22
#print axioms special23
#print axioms special24
#print axioms special25
#print axioms special26
#print axioms special27
#print axioms special28
#print axioms special29
#print axioms special30
#print axioms special31
#print axioms special32
#print axioms special33
#print axioms special34
#print axioms special35
#print axioms special36
#print axioms special37
#print axioms special38
#print axioms special39
#print axioms special40
#print axioms special41
#print axioms special42
#print axioms special43
end S610
