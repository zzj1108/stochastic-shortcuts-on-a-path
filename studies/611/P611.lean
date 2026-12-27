import Std
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace S611
def T : Int := 266266000
def K : Int := 862701840000
def W (p : Int) := 60*(T-p)
def U (a : Int) := K-9*a
def G (p a b : Int) := min (W p) (min (8*b) (9*a/2))
def C (p a : Int) := if 3*W p ≤ U a then 0 else W p/9
def H (p : Int) := W p/4
def I (p a b : Int) := max 0 (8*b + 5*W p/2 - K - G p a b)
structure Shadow (p a b e : Int) : Prop where
  p0 : 0 ≤ p
  p1 : p ≤ T
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  e0 : 0 ≤ e
  round : 3*(W p%9) ≤ U a
  budget : 8*b + 16*e ≤ K-W p
  outer : 16*b ≤ 2*K-3*W p
  small : 2*(W p-8*b) ≤ U a
  large : 8*b-W p ≤ U a
  low : 2*(8*b+8*e+2*W p-K) ≤ 9*a
structure Slice (p a b c d e f g h i : Int) : Prop where
  p0 : 0 ≤ p
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  d0 : 0 ≤ d
  e0 : 0 ≤ e
  f0 : 0 ≤ f
  g0 : 0 ≤ g
  h0 : 0 ≤ h
  i0 : 0 ≤ i
  ca : c ≤ a
  gb : g ≤ 8*b
  ga : 2*g ≤ 9*a
  hb : 4*h ≤ W p
  ci : 9*c+i ≤ W p
  gi : g+i ≤ W p
  be : 8*b+16*e ≤ K-W p
  c3 : 3*W p ≤ U a+27*c
  g2 : 2*W p ≤ U a+2*g
  veg : 8*b+8*e+2*W p ≤ K+g
  mix : W p+8*b ≤ U a+2*g
  charge : 8*b+3*W p ≤ K+g+2*h+i
  di : i ≤ 2*d
  iw : 2*i ≤ W p
  ad : 2*d ≤ U a
structure Strong (p a b c d e f g h i : Int) : Prop extends Slice p a b c d e f g h i where
  gdi : 2*W p + 2*d ≤ U a + 2*g + i
  cdi : W p + 2*d ≤ U a + 9*c + i
  dc : d ≤ 60*T
  g1 : W p + 2*d ≤ U a + g + i
  fz : f ≤ 0
variable {p a b c d e f g h i : Int}
theorem need (r : Slice p a b c d e f g h i) : Shadow p a b e := by
  have n : 9*c ≤ W p := by have := r.ci; have := r.i0; omega
  have q : c ≤ W p / 9 := by omega
  cases r
  constructor <;> unfold U W T K at * <;> omega
theorem coarse (r : Shadow p a b e) : 0 ≤ W p ∧ W p ≤ 60*T ∧ 0 ≤ U a ∧ 8*e ≤ K/2 := by
  cases r; unfold U W T K at *; omega
theorem gFacts (r : Shadow p a b e) :
    0 ≤ G p a b ∧ G p a b ≤ W p ∧ G p a b ≤ 8*b ∧ 2*G p a b ≤ 9*a ∧
    2*W p ≤ U a+2*G p a b ∧ W p+8*b ≤ U a+2*G p a b ∧
    8*b+8*e+2*W p ≤ K+G p a b := by
  obtain ⟨_,_,_,_⟩ := coarse r
  cases r; unfold G; unfold U W T K at *; omega
theorem cFacts (r : Shadow p a b e) :
    0 ≤ C p a ∧ C p a ≤ a ∧ 9*C p a ≤ W p ∧ 3*W p ≤ U a + 27*C p a := by
  obtain ⟨_,_,_,_⟩ := coarse r
  have z : W p = 9*(W p/9)+W p%9 := by omega
  cases r; unfold C; split <;> unfold U W T K at * <;> omega
theorem iFacts (r : Shadow p a b e) :
    0 ≤ I p a b ∧ 2*I p a b ≤ W p ∧ G p a b + I p a b ≤ W p ∧
    8*b + 3*W p ≤ K+G p a b + 2*H p + I p a b := by
  obtain ⟨_,_,_,_,_,_,_⟩ := gFacts r
  have hh : 4*H p = W p := by unfold H W; omega
  have := r.outer; have := r.e0
  unfold I; omega
theorem positiveI (r : Shadow p a b e) (s : 0 < I p a b) :
    9*a ≤ 2*W p ∧ 3*W p ≤ U a ∧ C p a = 0 := by
  obtain ⟨_,_,_,_⟩ := coarse r
  have := r.outer
  unfold I G at s
  have x : 9*a ≤ 2*W p := by unfold U W T K at *; omega
  have y : 3*W p ≤ U a := by unfold U W T K at *; omega
  exact ⟨x,y,if_pos y⟩
theorem build (r : Shadow p a b e) :
    Strong p a b (C p a) (I p a b) e 0 (G p a b) (H p) (I p a b) := by
  obtain ⟨_,_,_,_⟩ := coarse r
  obtain ⟨_,_,_,_,_,_,_⟩ := gFacts r
  obtain ⟨_,_,_,_⟩ := iFacts r
  obtain ⟨_,_,_,_⟩ := cFacts r
  have hh : 4*H p = W p := by unfold H W; omega
  have big : I p a b = 0 ∨ (9*a ≤ 2*W p ∧ 3*W p ≤ U a ∧ C p a = 0) := by
    by_cases z : I p a b = 0
    · exact .inl z
    · exact .inr (positiveI r (by omega))
  cases r
  constructor
  · constructor <;> omega
  all_goals omega
theorem iffSlice : Shadow p a b e ↔ ∃ c d f g h i, Slice p a b c d e f g h i := by
  constructor
  · intro r; exact ⟨_,_,_,_,_,_,(build r).toSlice⟩
  · rintro ⟨_,_,_,_,_,_,r⟩; exact need r
theorem iffStrong : Shadow p a b e ↔ ∃ c d f g h i, Strong p a b c d e f g h i := by
  constructor
  · intro r; exact ⟨_,_,_,_,_,_,build r⟩
  · rintro ⟨_,_,_,_,_,_,r⟩; exact need r.toSlice

theorem four (r : Shadow p a b e) :
    8*b+16*e-3180*T ≤ 60*p ∧ 8*b-3150*T ≤ 90*p ∧
    9*a-16*b-3120*T ≤ 120*p ∧ 16*b+16*e-9*a-6240*T ≤ 240*p := by
  cases r; unfold W U K T at *; omega
theorem upperP (r : Shadow p a b e) : 9*a+8*b+60*p ≤ 3300*T := by
  cases r; unfold W U K T at *; omega
theorem zeroTest (r : Shadow p a b e) :
    Shadow 0 a b e ↔ a ≤ 360*T-2 ∧ 8*b+16*e ≤ 3180*T ∧ 8*b ≤ 3150*T ∧
      9*a-16*b ≤ 3120*T ∧ 16*b+16*e-9*a ≤ 6240*T := by
  constructor
  · intro t; cases t; unfold W U K T at *; omega
  · intro t; cases r; constructor <;> simp only [W,U,K,T] at * <;> omega
theorem trigger (r : Shadow p a b e)
    (z : 360*T-1 ≤ a ∨ 3180*T < 8*b+16*e ∨ 3150*T < 8*b ∨
    3120*T < 9*a-16*b ∨ 6240*T < 16*b+16*e-9*a) : 0 < p := by
  have i := zeroTest r; have := r.p0
  by_cases h : p = 0
  · subst p; have := i.mp r; omega
  · omega
theorem edge (r : Shadow p a b e) (k : a = 360*T) :
    p%6 = 4 ∧ 8*b = W p ∧ 4 ≤ p := by
  cases r
  unfold W U K T at *
  omega
theorem edgeExample : Shadow 4 95855760000 1996994970 0 := by
  constructor <;> decide
theorem maxP (l : 0 ≤ p) (u : p ≤ T) : Shadow p 0 0 0 := by
  constructor <;> simp only [W,U,K,T] at * <;> omega
theorem near (r : Shadow p a b e) (s : Int) (k : 360*T-s ≤ a) :
    W p - 9*s/2 ≤ 8*b ∧ 8*b ≤ W p+9*s := by
  cases r; unfold U K T at *; omega
theorem maximizeA (l : 0 ≤ p) (u : p ≤ T) :
    ∃ b, Shadow p (360*T - (if p%6 = 4 then 0 else if p%3=0 then 2 else 1)) b 0 := by
  refine ⟨W p/8, ?_⟩
  have m : W p%8 = 0 ∨ W p%8 = 4 := by unfold W T; omega
  have k : p%6=4 → W p%8=0 ∧ W p%9=0 := by unfold W T; omega
  have z : p%3 ≠ 0 → W p%9 ≤ 3 := by unfold W T; omega
  split
  · have j := k (by assumption); constructor <;> simp only [W,U,K,T] at * <;> omega
  · split
    · constructor <;> simp only [W,U,K,T] at * <;> omega
    · have := z (by assumption); constructor <;> simp only [W,U,K,T] at * <;> omega
theorem capB (r : Shadow p a b e) : b ≤ (3150*T+90*p)/8 := by
  have := four r; omega
theorem maximizeB (l : 0 ≤ p) (u : p ≤ T) :
    Shadow p (W p/6) ((3150*T+90*p)/8) 0 := by
  constructor <;> simp only [W,U,K,T] at * <;> omega
theorem emptyA (r : Shadow p 0 b e) : 8*b+8*e ≤ 3120*T+120*p := by
  cases r; unfold W U K T at *; omega
theorem jointZero (r : Shadow 0 a b e) (s : a=95855759998) :
    1996994999 ≤ b ∧ b ≤ 1996995002 := by
  cases r; unfold W U K T at *; omega
theorem firstZero : Shadow 0 95855759998 1996994999 0 := by constructor <;> decide
theorem secondZero : Shadow 0 95855759998 1996995002 0 := by constructor <;> decide
theorem zeroB (r : Shadow p a 0 e) : 9*a ≤ 3120*T+120*p := by
  have := four r; omega
theorem sharpZeroB (l : 0 ≤ p) (u : p ≤ T) :
    Shadow p ((3120*T+120*p)/9) 0 0 := by
  have k : W p = 0 ∨ 60 ≤ W p := by unfold W; omega
  rcases k with k|k <;> constructor <;> simp only [W,U,K,T] at * <;> omega
theorem strongBox (r : Strong p a b c d e f g h i) :
    p ≤ T ∧ a ≤ 360*T ∧ b ≤ 405*T ∧ c ≤ 7*T ∧ d ≤ 60*T ∧
    e ≤ 203*T ∧ f = 0 ∧ g ≤ 60*T ∧ h ≤ 15*T ∧ i ≤ 30*T := by
  obtain ⟨s,_,_,_,_,_⟩ := r
  cases s; unfold W U K T at *; omega
structure Diagram (L : Nat → Int) (p a b c d e f g h i : Int) (z : Nat → Int) : Prop where
  nn : ∀ j, j < 92 → 0 ≤ L j
  zn : ∀ j, 0 ≤ z j
  fn : 0 ≤ f
  eq0 : L 0 = (18)*a
  eq1 : L 1 = (18)*c
  eq2 : L 2 = 1 * L 0 - L 1
  eq3 : L 3 = (16)*b
  eq4 : L 4 = 1 * L 3
  eq5 : L 5 = (2)*g
  eq6 : L 6 = 1 * L 4 - L 5
  eq7 : L 7 = 1 * L 0
  eq8 : L 8 = 1 * L 7 - L 5 - L 5
  eq9 : L 9 = 1
  eq10 : L 10 = 3250 * L 9
  eq11 : L 11 = 57 * L 10
  eq12 : L 12 = 3249 * L 10 - L 11
  eq13 : L 13 = 1 * L 12
  eq14 : L 14 = 57 * L 12 - L 13
  eq15 : L 15 = 3248 * L 12 - L 14 - L 13 - L 14
  eq16 : L 16 = 55 * L 13
  eq17 : L 17 = 1 * L 15 - L 16
  eq18 : L 18 = 1 * L 17
  eq19 : L 19 = 1 * L 18
  eq20 : L 20 = 1 * L 19
  eq21 : L 21 = 1 * L 20
  eq22 : L 22 = 1 * L 21
  eq23 : L 23 = (120)*p
  eq24 : L 24 = 1 * L 22 - L 23
  eq25 : L 25 = 1 * L 24
  eq26 : L 26 = 1 * L 25
  eq27 : L 27 = 1 * L 26
  eq28 : L 28 = (4)*h
  eq29 : L 29 = 1 * L 27 - L 28 - L 28
  eq30 : L 30 = 1 * L 24
  eq31 : L 31 = 1 * L 30
  eq32 : L 32 = 1 * L 31 - L 1
  eq33 : L 33 = (2)*i
  eq34 : L 34 = 1 * L 32 - L 33
  eq35 : L 35 = 1 * L 31
  eq36 : L 36 = 1 * L 35 - L 33 - L 5
  eq37 : L 37 = 57 * L 15 - L 17 - L 16 - L 17
  eq38 : L 38 = 1 * L 17
  eq39 : L 39 = 1 * L 37 - L 38
  eq40 : L 40 = 1 * L 18
  eq41 : L 41 = 1 * L 39 - L 40
  eq42 : L 42 = 1 * L 41
  eq43 : L 43 = 1 * L 42
  eq44 : L 44 = 1 * L 43
  eq45 : L 45 = 1 * L 44 - L 24
  eq46 : L 46 = 1 * L 45
  eq47 : L 47 = 1 * L 46 - L 3
  eq48 : L 48 = (16)*e
  eq49 : L 49 = 1 * L 47 - L 48 - L 48
  eq50 : L 50 = 1 * L 42
  eq51 : L 51 = 1 * L 50
  eq52 : L 52 = 1 * L 51 - L 24
  eq53 : L 53 = 1 * L 52
  eq54 : L 54 = 1 * L 53
  eq55 : L 55 = 1 * L 31 - L 1
  eq56 : L 56 = 1 * L 54 - L 55
  eq57 : L 57 = (2)*z 21
  eq58 : L 58 = 1 * L 2
  eq59 : L 59 = 1 * L 55
  eq60 : L 60 = 1 * L 56 - L 57 - L 58 - L 59
  eq61 : L 61 = 1 * L 51 - L 24
  eq62 : L 62 = 1 * L 61 - L 25
  eq63 : L 63 = 1 * L 62
  eq64 : L 64 = 1 * L 63
  eq65 : L 65 = (2)*z 15
  eq66 : L 66 = 1 * L 64 - L 65 - L 8
  eq67 : L 67 = 1 * L 46
  eq68 : L 68 = 1 * L 25
  eq69 : L 69 = 1 * L 68
  eq70 : L 70 = 1 * L 67 - L 48 - L 69
  eq71 : L 71 = 1 * L 70 - L 6
  eq72 : L 72 = 1 * L 46 - L 3
  eq73 : L 73 = 1 * L 72
  eq74 : L 74 = 1 * L 73 - L 8
  eq75 : L 75 = 1 * L 63
  eq76 : L 76 = (1)*z 18
  eq77 : L 77 = 1 * L 68
  eq78 : L 78 = 1 * L 77 - L 28 - L 33
  eq79 : L 79 = 1 * L 3
  eq80 : L 80 = 1 * L 79 - L 5
  eq81 : L 81 = 1 * L 75 - L 76 - L 78 - L 80
  eq82 : L 82 = (4)*d
  eq83 : L 83 = 1 * L 82 - L 33
  eq84 : L 84 = 1 * L 31
  eq85 : L 85 = 1 * L 84 - L 33 - L 33
  eq86 : L 86 = 1 * L 44
  eq87 : L 87 = 1 * L 86
  eq88 : L 88 = 1 * L 87 - L 0
  eq89 : L 89 = 1 * L 88 - L 82
  eq90 : L 90 = (2)*z 19
  eq91 : L 91 = 1 * L 89 - L 90
variable {L z : Nat → Int} (Q : Diagram L p a b c d e f g h i z)
include Q
theorem row0 : L 0 = (18)*a := by
  have := Q.eq0
  omega
theorem row1 : L 1 = (18)*c := by
  have := Q.eq1
  omega
theorem row2 : L 2 = (18)*a + (-18)*c := by
  have := Q.eq2
  have y0 := row0 Q
  have y1 := row1 Q
  omega
theorem row3 : L 3 = (16)*b := by
  have := Q.eq3
  omega
theorem row4 : L 4 = (16)*b := by
  have := Q.eq4
  have y3 := row3 Q
  omega
theorem row5 : L 5 = (2)*g := by
  have := Q.eq5
  omega
theorem row6 : L 6 = (16)*b + (-2)*g := by
  have := Q.eq6
  have y4 := row4 Q
  have y5 := row5 Q
  omega
theorem row7 : L 7 = (18)*a := by
  have := Q.eq7
  have y0 := row0 Q
  omega
theorem row8 : L 8 = (18)*a + (-4)*g := by
  have := Q.eq8
  have y5 := row5 Q
  have y7 := row7 Q
  omega
theorem row9 : L 9 = 1 := by
  have := Q.eq9
  omega
theorem row10 : L 10 = 3250 := by
  have := Q.eq10
  have y9 := row9 Q
  omega
theorem row11 : L 11 = 185250 := by
  have := Q.eq11
  have y10 := row10 Q
  omega
theorem row12 : L 12 = 10374000 := by
  have := Q.eq12
  have y10 := row10 Q
  have y11 := row11 Q
  omega
theorem row13 : L 13 = 10374000 := by
  have := Q.eq13
  have y12 := row12 Q
  omega
theorem row14 : L 14 = 580944000 := by
  have := Q.eq14
  have y12 := row12 Q
  have y13 := row13 Q
  omega
theorem row15 : L 15 = 32522490000 := by
  have := Q.eq15
  have y12 := row12 Q
  have y13 := row13 Q
  have y14 := row14 Q
  omega
theorem row16 : L 16 = 570570000 := by
  have := Q.eq16
  have y13 := row13 Q
  omega
theorem row17 : L 17 = 31951920000 := by
  have := Q.eq17
  have y15 := row15 Q
  have y16 := row16 Q
  omega
theorem row18 : L 18 = 31951920000 := by
  have := Q.eq18
  have y17 := row17 Q
  omega
theorem row19 : L 19 = 31951920000 := by
  have := Q.eq19
  have y18 := row18 Q
  omega
theorem row20 : L 20 = 31951920000 := by
  have := Q.eq20
  have y19 := row19 Q
  omega
theorem row21 : L 21 = 31951920000 := by
  have := Q.eq21
  have y20 := row20 Q
  omega
theorem row22 : L 22 = 31951920000 := by
  have := Q.eq22
  have y21 := row21 Q
  omega
theorem row23 : L 23 = (120)*p := by
  have := Q.eq23
  omega
theorem row24 : L 24 = 31951920000 + (-120)*p := by
  have := Q.eq24
  have y22 := row22 Q
  have y23 := row23 Q
  omega
theorem row25 : L 25 = 31951920000 + (-120)*p := by
  have := Q.eq25
  have y24 := row24 Q
  omega
theorem row26 : L 26 = 31951920000 + (-120)*p := by
  have := Q.eq26
  have y25 := row25 Q
  omega
theorem row27 : L 27 = 31951920000 + (-120)*p := by
  have := Q.eq27
  have y26 := row26 Q
  omega
theorem row28 : L 28 = (4)*h := by
  have := Q.eq28
  omega
theorem row29 : L 29 = 31951920000 + (-120)*p + (-8)*h := by
  have := Q.eq29
  have y27 := row27 Q
  have y28 := row28 Q
  omega
theorem row30 : L 30 = 31951920000 + (-120)*p := by
  have := Q.eq30
  have y24 := row24 Q
  omega
theorem row31 : L 31 = 31951920000 + (-120)*p := by
  have := Q.eq31
  have y30 := row30 Q
  omega
theorem row32 : L 32 = 31951920000 + (-120)*p + (-18)*c := by
  have := Q.eq32
  have y1 := row1 Q
  have y31 := row31 Q
  omega
theorem row33 : L 33 = (2)*i := by
  have := Q.eq33
  omega
theorem row34 : L 34 = 31951920000 + (-120)*p + (-18)*c + (-2)*i := by
  have := Q.eq34
  have y32 := row32 Q
  have y33 := row33 Q
  omega
theorem row35 : L 35 = 31951920000 + (-120)*p := by
  have := Q.eq35
  have y31 := row31 Q
  omega
theorem row36 : L 36 = 31951920000 + (-120)*p + (-2)*g + (-2)*i := by
  have := Q.eq36
  have y5 := row5 Q
  have y33 := row33 Q
  have y35 := row35 Q
  omega
theorem row37 : L 37 = 1789307520000 := by
  have := Q.eq37
  have y15 := row15 Q
  have y16 := row16 Q
  have y17 := row17 Q
  omega
theorem row38 : L 38 = 31951920000 := by
  have := Q.eq38
  have y17 := row17 Q
  omega
theorem row39 : L 39 = 1757355600000 := by
  have := Q.eq39
  have y37 := row37 Q
  have y38 := row38 Q
  omega
theorem row40 : L 40 = 31951920000 := by
  have := Q.eq40
  have y18 := row18 Q
  omega
theorem row41 : L 41 = 1725403680000 := by
  have := Q.eq41
  have y39 := row39 Q
  have y40 := row40 Q
  omega
theorem row42 : L 42 = 1725403680000 := by
  have := Q.eq42
  have y41 := row41 Q
  omega
theorem row43 : L 43 = 1725403680000 := by
  have := Q.eq43
  have y42 := row42 Q
  omega
theorem row44 : L 44 = 1725403680000 := by
  have := Q.eq44
  have y43 := row43 Q
  omega
theorem row45 : L 45 = 1693451760000 + (120)*p := by
  have := Q.eq45
  have y24 := row24 Q
  have y44 := row44 Q
  omega
theorem row46 : L 46 = 1693451760000 + (120)*p := by
  have := Q.eq46
  have y45 := row45 Q
  omega
theorem row47 : L 47 = 1693451760000 + (120)*p + (-16)*b := by
  have := Q.eq47
  have y3 := row3 Q
  have y46 := row46 Q
  omega
theorem row48 : L 48 = (16)*e := by
  have := Q.eq48
  omega
theorem row49 : L 49 = 1693451760000 + (120)*p + (-16)*b + (-32)*e := by
  have := Q.eq49
  have y47 := row47 Q
  have y48 := row48 Q
  omega
theorem row50 : L 50 = 1725403680000 := by
  have := Q.eq50
  have y42 := row42 Q
  omega
theorem row51 : L 51 = 1725403680000 := by
  have := Q.eq51
  have y50 := row50 Q
  omega
theorem row52 : L 52 = 1693451760000 + (120)*p := by
  have := Q.eq52
  have y24 := row24 Q
  have y51 := row51 Q
  omega
theorem row53 : L 53 = 1693451760000 + (120)*p := by
  have := Q.eq53
  have y52 := row52 Q
  omega
theorem row54 : L 54 = 1693451760000 + (120)*p := by
  have := Q.eq54
  have y53 := row53 Q
  omega
theorem row55 : L 55 = 31951920000 + (-120)*p + (-18)*c := by
  have := Q.eq55
  have y1 := row1 Q
  have y31 := row31 Q
  omega
theorem row56 : L 56 = 1661499840000 + (240)*p + (18)*c := by
  have := Q.eq56
  have y54 := row54 Q
  have y55 := row55 Q
  omega
theorem row57 : L 57 = (2)*z 21 := by
  have := Q.eq57
  omega
theorem row58 : L 58 = (18)*a + (-18)*c := by
  have := Q.eq58
  have y2 := row2 Q
  omega
theorem row59 : L 59 = 31951920000 + (-120)*p + (-18)*c := by
  have := Q.eq59
  have y55 := row55 Q
  omega
theorem row60 : L 60 = 1629547920000 + (360)*p + (-18)*a + (54)*c + (-2)*z 21 := by
  have := Q.eq60
  have y56 := row56 Q
  have y57 := row57 Q
  have y58 := row58 Q
  have y59 := row59 Q
  omega
theorem row61 : L 61 = 1693451760000 + (120)*p := by
  have := Q.eq61
  have y24 := row24 Q
  have y51 := row51 Q
  omega
theorem row62 : L 62 = 1661499840000 + (240)*p := by
  have := Q.eq62
  have y25 := row25 Q
  have y61 := row61 Q
  omega
theorem row63 : L 63 = 1661499840000 + (240)*p := by
  have := Q.eq63
  have y62 := row62 Q
  omega
theorem row64 : L 64 = 1661499840000 + (240)*p := by
  have := Q.eq64
  have y63 := row63 Q
  omega
theorem row65 : L 65 = (2)*z 15 := by
  have := Q.eq65
  omega
theorem row66 : L 66 = 1661499840000 + (240)*p + (-18)*a + (4)*g + (-2)*z 15 := by
  have := Q.eq66
  have y8 := row8 Q
  have y64 := row64 Q
  have y65 := row65 Q
  omega
theorem row67 : L 67 = 1693451760000 + (120)*p := by
  have := Q.eq67
  have y46 := row46 Q
  omega
theorem row68 : L 68 = 31951920000 + (-120)*p := by
  have := Q.eq68
  have y25 := row25 Q
  omega
theorem row69 : L 69 = 31951920000 + (-120)*p := by
  have := Q.eq69
  have y68 := row68 Q
  omega
theorem row70 : L 70 = 1661499840000 + (240)*p + (-16)*e := by
  have := Q.eq70
  have y48 := row48 Q
  have y67 := row67 Q
  have y69 := row69 Q
  omega
theorem row71 : L 71 = 1661499840000 + (240)*p + (-16)*b + (-16)*e + (2)*g := by
  have := Q.eq71
  have y6 := row6 Q
  have y70 := row70 Q
  omega
theorem row72 : L 72 = 1693451760000 + (120)*p + (-16)*b := by
  have := Q.eq72
  have y3 := row3 Q
  have y46 := row46 Q
  omega
theorem row73 : L 73 = 1693451760000 + (120)*p + (-16)*b := by
  have := Q.eq73
  have y72 := row72 Q
  omega
theorem row74 : L 74 = 1693451760000 + (120)*p + (-18)*a + (-16)*b + (4)*g := by
  have := Q.eq74
  have y8 := row8 Q
  have y73 := row73 Q
  omega
theorem row75 : L 75 = 1661499840000 + (240)*p := by
  have := Q.eq75
  have y63 := row63 Q
  omega
theorem row76 : L 76 = (1)*z 18 := by
  have := Q.eq76
  omega
theorem row77 : L 77 = 31951920000 + (-120)*p := by
  have := Q.eq77
  have y68 := row68 Q
  omega
theorem row78 : L 78 = 31951920000 + (-120)*p + (-4)*h + (-2)*i := by
  have := Q.eq78
  have y28 := row28 Q
  have y33 := row33 Q
  have y77 := row77 Q
  omega
theorem row79 : L 79 = (16)*b := by
  have := Q.eq79
  have y3 := row3 Q
  omega
theorem row80 : L 80 = (16)*b + (-2)*g := by
  have := Q.eq80
  have y5 := row5 Q
  have y79 := row79 Q
  omega
theorem row81 : L 81 = 1629547920000 + (360)*p + (-16)*b + (2)*g + (4)*h + (2)*i + (-1)*z 18 := by
  have := Q.eq81
  have y75 := row75 Q
  have y76 := row76 Q
  have y78 := row78 Q
  have y80 := row80 Q
  omega
theorem row82 : L 82 = (4)*d := by
  have := Q.eq82
  omega
theorem row83 : L 83 = (4)*d + (-2)*i := by
  have := Q.eq83
  have y33 := row33 Q
  have y82 := row82 Q
  omega
theorem row84 : L 84 = 31951920000 + (-120)*p := by
  have := Q.eq84
  have y31 := row31 Q
  omega
theorem row85 : L 85 = 31951920000 + (-120)*p + (-4)*i := by
  have := Q.eq85
  have y33 := row33 Q
  have y84 := row84 Q
  omega
theorem row86 : L 86 = 1725403680000 := by
  have := Q.eq86
  have y44 := row44 Q
  omega
theorem row87 : L 87 = 1725403680000 := by
  have := Q.eq87
  have y86 := row86 Q
  omega
theorem row88 : L 88 = 1725403680000 + (-18)*a := by
  have := Q.eq88
  have y0 := row0 Q
  have y87 := row87 Q
  omega
theorem row89 : L 89 = 1725403680000 + (-18)*a + (-4)*d := by
  have := Q.eq89
  have y82 := row82 Q
  have y88 := row88 Q
  omega
theorem row90 : L 90 = (2)*z 19 := by
  have := Q.eq90
  omega
theorem row91 : L 91 = 1725403680000 + (-18)*a + (-4)*d + (-2)*z 19 := by
  have := Q.eq91
  have y89 := row89 Q
  have y90 := row90 Q
  omega
theorem deriveSlice : Slice p a b c d e f g h i := by
  constructor
  · have y := row23 Q; have x := Q.nn 23 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row0 Q; have x := Q.nn 0 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row3 Q; have x := Q.nn 3 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row1 Q; have x := Q.nn 1 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row82 Q; have x := Q.nn 82 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row48 Q; have x := Q.nn 48 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · exact Q.fn
  · have y := row5 Q; have x := Q.nn 5 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row28 Q; have x := Q.nn 28 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row33 Q; have x := Q.nn 33 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row2 Q; have x := Q.nn 2 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row6 Q; have x := Q.nn 6 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row8 Q; have x := Q.nn 8 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row29 Q; have x := Q.nn 29 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row34 Q; have x := Q.nn 34 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row36 Q; have x := Q.nn 36 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row49 Q; have x := Q.nn 49 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row60 Q; have x := Q.nn 60 (by decide)
    have w21 := Q.zn 21
    simp only [W,U,T,K] at * <;> omega
  · have y := row66 Q; have x := Q.nn 66 (by decide)
    have w15 := Q.zn 15
    simp only [W,U,T,K] at * <;> omega
  · have y := row71 Q; have x := Q.nn 71 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row74 Q; have x := Q.nn 74 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row81 Q; have x := Q.nn 81 (by decide)
    have w18 := Q.zn 18
    simp only [W,U,T,K] at * <;> omega
  · have y := row83 Q; have x := Q.nn 83 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row85 Q; have x := Q.nn 85 (by decide)
    simp only [W,U,T,K] at * <;> omega
  · have y := row91 Q; have x := Q.nn 91 (by decide)
    have w19 := Q.zn 19
    simp only [W,U,T,K] at * <;> omega
theorem main : Shadow p a b e := need (deriveSlice Q)
theorem graphEdge (w : a = 360*T) : p%6=4 ∧ 8*b=W p ∧ 4≤p := edge (main Q) w
section
omit Q
theorem support0 (r : Strong p a b c d e f g h i) : 0 ≤ 266266000 := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support1 (r : Strong p a b c d e f g h i) : 0 ≤ (1)*p := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support2 (r : Strong p a b c d e f g h i) : 0 ≤ (1)*a := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support3 (r : Strong p a b c d e f g h i) : 0 ≤ (1)*b := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support4 (r : Strong p a b c d e f g h i) : 0 ≤ (1)*c := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support5 (r : Strong p a b c d e f g h i) : 0 ≤ (1)*d := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support6 (r : Strong p a b c d e f g h i) : 0 ≤ (1)*e := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support7 (r : Strong p a b c d e f g h i) : 0 ≤ (1)*f := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support8 (r : Strong p a b c d e f g h i) : 0 ≤ (1)*g := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support9 (r : Strong p a b c d e f g h i) : 0 ≤ (1)*h := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support10 (r : Strong p a b c d e f g h i) : 0 ≤ (1)*i := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support11 (r : Strong p a b c d e f g h i) : 0 ≤ (1)*a + (-1)*c := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support12 (r : Strong p a b c d e f g h i) : 0 ≤ (8)*b + (-1)*g := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support13 (r : Strong p a b c d e f g h i) : 0 ≤ (9)*a + (-2)*g := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support14 (r : Strong p a b c d e f g h i) : 0 ≤ 3993990000 + (-15)*p + (-1)*h := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support15 (r : Strong p a b c d e f g h i) : 0 ≤ 15975960000 + (-60)*p + (-9)*c + (-1)*i := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support16 (r : Strong p a b c d e f g h i) : 0 ≤ 15975960000 + (-60)*p + (-1)*g + (-1)*i := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support17 (r : Strong p a b c d e f g h i) : 0 ≤ 211681470000 + (15)*p + (-2)*b + (-4)*e := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support18 (r : Strong p a b c d e f g h i) : 0 ≤ 814773960000 + (180)*p + (-9)*a + (27)*c := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support19 (r : Strong p a b c d e f g h i) : 0 ≤ 830749920000 + (120)*p + (-9)*a + (2)*g := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support20 (r : Strong p a b c d e f g h i) : 0 ≤ 830749920000 + (120)*p + (-8)*b + (-8)*e + (1)*g := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support21 (r : Strong p a b c d e f g h i) : 0 ≤ 846725880000 + (60)*p + (-9)*a + (-8)*b + (2)*g := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support22 (r : Strong p a b c d e f g h i) : 0 ≤ 1629547920000 + (360)*p + (-16)*b + (2)*g + (4)*h + (2)*i := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support23 (r : Strong p a b c d e f g h i) : 0 ≤ (2)*d + (-1)*i := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support24 (r : Strong p a b c d e f g h i) : 0 ≤ 7987980000 + (-30)*p + (-1)*i := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support25 (r : Strong p a b c d e f g h i) : 0 ≤ 862701840000 + (-9)*a + (-2)*d := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support26 (r : Strong p a b c d e f g h i) : 0 ≤ 830749920000 + (120)*p + (-9)*a + (-2)*d + (2)*g + (1)*i := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support27 (r : Strong p a b c d e f g h i) : 0 ≤ 846725880000 + (60)*p + (-9)*a + (9)*c + (-2)*d + (1)*i := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support28 (r : Strong p a b c d e f g h i) : 0 ≤ 15975960000 + (-1)*d := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support29 (r : Strong p a b c d e f g h i) : 0 ≤ 846725880000 + (60)*p + (-9)*a + (-2)*d + (1)*g + (1)*i := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
theorem support30 (r : Strong p a b c d e f g h i) : 0 ≤ (-1)*f := by
  obtain ⟨s,_,_,_,_,_⟩ := r; cases s; simp only [W,U,T,K] at * <;> omega
end
#print axioms need
#print axioms coarse
#print axioms gFacts
#print axioms cFacts
#print axioms iFacts
#print axioms positiveI
#print axioms build
#print axioms iffSlice
#print axioms iffStrong
#print axioms four
#print axioms upperP
#print axioms zeroTest
#print axioms trigger
#print axioms edge
#print axioms edgeExample
#print axioms maxP
#print axioms near
#print axioms maximizeA
#print axioms capB
#print axioms maximizeB
#print axioms emptyA
#print axioms jointZero
#print axioms firstZero
#print axioms secondZero
#print axioms zeroB
#print axioms sharpZeroB
#print axioms strongBox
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
#print axioms row56
#print axioms row57
#print axioms row58
#print axioms row59
#print axioms row60
#print axioms row61
#print axioms row62
#print axioms row63
#print axioms row64
#print axioms row65
#print axioms row66
#print axioms row67
#print axioms row68
#print axioms row69
#print axioms row70
#print axioms row71
#print axioms row72
#print axioms row73
#print axioms row74
#print axioms row75
#print axioms row76
#print axioms row77
#print axioms row78
#print axioms row79
#print axioms row80
#print axioms row81
#print axioms row82
#print axioms row83
#print axioms row84
#print axioms row85
#print axioms row86
#print axioms row87
#print axioms row88
#print axioms row89
#print axioms row90
#print axioms row91
#print axioms deriveSlice
#print axioms main
#print axioms graphEdge
#print axioms support0
#print axioms support1
#print axioms support2
#print axioms support3
#print axioms support4
#print axioms support5
#print axioms support6
#print axioms support7
#print axioms support8
#print axioms support9
#print axioms support10
#print axioms support11
#print axioms support12
#print axioms support13
#print axioms support14
#print axioms support15
#print axioms support16
#print axioms support17
#print axioms support18
#print axioms support19
#print axioms support20
#print axioms support21
#print axioms support22
#print axioms support23
#print axioms support24
#print axioms support25
#print axioms support26
#print axioms support27
#print axioms support28
#print axioms support29
#print axioms support30
end S611
