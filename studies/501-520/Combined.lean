import Std
namespace Study501

theorem loss (k : Nat) : 2*k≤k*k+k := by
  by_cases h : k=0
  · simp [h]
  have t := Nat.mul_le_mul_left k (show 1≤k by omega)
  omega
theorem entry (a b c d q : Int) (x : c≥ -a-b) (y : d≤ -1)
    (z : q=96+792*d-16*c) : q≤ -696+16*(a+b) := by omega
theorem cancel (a b x y z : Int) (l : x≤683-32*a) (r : y≤683-32*b)
    (t : z≤ -696+16*(a+b)) : x+y+2*z≤ -26 := by omega
theorem constants : 96*3080=667*439+2867 ∧ 96+15*213=683+16*163 := by decide

-- audit
#print axioms loss
#print axioms entry
#print axioms cancel
#print axioms constants
end Study501

namespace Study502

theorem endpoints : 2370*3080=16621*439+2981 ∧ 2370+68373=400*163+5543 ∧
    100*213=20016+4*321 := by decide
theorem range (q c : Int) (l : -5543≤q) (u : q≤5543) :
    (q=22386-400*c → 43≤c ∧ c≤69) ∧ (q=2370-400*c → c≤19) := by omega
theorem localMean (s : Nat) (a : 40000*s≤100*163*22386+321*5543) :
    s≤9166 ∧ s<163*57 := by omega

-- audit
#print axioms endpoints
#print axioms range
#print axioms localMean
end Study502

namespace Study503

def sq : List Int → Int
  | [] => 0
  | a::l => a*a+sq l
theorem point (a : Int) : 0≤a*a+a := by
  have h : 0≤a*(a+1) := by
    by_cases p : 0≤a
    · exact Int.mul_nonneg p (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simpa [Int.mul_add] using h
theorem bound (l : List Int) : -l.sum≤sq l := by
  induction l with
  | nil => decide
  | cons x l ih =>
    simp only [List.sum_cons, sq]
    have h := point x
    omega
theorem star (l : List Int) (s : l.sum= -489)
    (h : 0≤2370*9+68373*5-20016*8-400*(20+sq l)) : False := by
  have k := bound l
  omega

-- audit
#print axioms point
#print axioms bound
#print axioms star
end Study503

namespace Study504

theorem longOdd (n k : Nat) (h : 106≤n) (l : 7≤k) (u : k*(n-70)≤2*n) :
    False := by
  have a := Nat.mul_le_mul_right (n-70) l
  omega
theorem pentagon (n : Nat) (a : 106≤n) (b : n-5≤5*18) : False := by omega
theorem split (p q d : Nat) (x : d+p+q=162) (h : d≤56)
    (a : 55*(p+1)≤3080) (b : 55*(q+1)≤3080) :
    51≤p ∧ 51≤q ∧ 52≤d := by omega

-- audit
#print axioms longOdd
#print axioms pentagon
#print axioms split
end Study504

namespace Study505

theorem conflict (p q d a b t : Nat) (x : p+q+d=162)
    (f : p≤a+36) (g : q≤b+36) (h : p+b≤70)
    (u : 163*d+13*(a+b)≤t) (r : t≤9166) : False := by omega
theorem spread (a b c : Nat) (n : a+b+c=163) (x : a≤55) (y : b≤55) (z : c≤55) :
    53≤a ∧ 53≤b ∧ 53≤c := by omega
theorem clash (a b : Nat) (x : 51≤a) (y : 51≤b) : 69<a+b := by omega

-- audit
#print axioms conflict
#print axioms spread
#print axioms clash
end Study505

namespace Study506

theorem across (s k i : Nat) (a : 2*i≤k) (b : 53≤s)
    (c : s+k≤70+i) : k≤34 := by omega
theorem lineSize (n : Nat) (h : 53≤n ∧ n≤55) : 54≤n+1 ∧ n+1≤56 := by omega
theorem spectrum (t : Int) (a : t= -8 ∨ t= -2 ∨ t= -1 ∨ t=0 ∨ t=7) :
    t*t+t≤56 := by
  rcases a with e|e|e|e|e <;> subst t <;> decide
theorem attained : ((-8:Int)*(-8)+(-8)=56) ∧ 7*7+7=56 := by decide

-- audit
#print axioms across
#print axioms lineSize
#print axioms spectrum
#print axioms attained
end Study506

namespace Study507

theorem sizes : 57*56=3192 ∧ 57+3192=56*56+56+57 ∧ 1+57+3192=3250 := by decide
theorem counts (a b : Nat) (x : a+b=3135) (t : 7*a=8*b) :
    a=1672 ∧ b=1463 := by omega
theorem walk (d a c : Nat) (x : d+a+c=1) :
    (d=1 → a+c=0) ∧ (a=1 → c=0) ∧ c≤1 := by omega

-- audit
#print axioms sizes
#print axioms counts
#print axioms walk
end Study507

namespace Study508

theorem neighbors (a b : Nat) (s : 2+a=57+b) : 55≤a := by omega
theorem sumImpossible (x y z : Int) (a : x=57) (b : y=57) (c : z=57)
    (h : x+y=z) : False := by omega
theorem projection (t : Int) (a : t=0 ∨ t=1) : (4*t-2)^2=4 := by
  rcases a with e|e <;> subst t <;> decide
theorem dimension (r : Nat) (a : 110≤r*(r-1)) : 11≤r := by
  apply Classical.byContradiction
  intro h
  have b := Nat.mul_le_mul (show r≤10 by omega) (show r-1≤9 by omega)
  omega

-- audit
#print axioms neighbors
#print axioms sumImpossible
#print axioms projection
#print axioms dimension
end Study508

namespace Study509

theorem twoForks (n : Nat) : 2*(4*(n+1)+4)=2*(4*n+8) := by omega
theorem arms (a b c : Nat) (h : a=1) (l : b=2) (m : c≤4) : 1+a+b+c≤8 := by omega
theorem boundary : 10+5+5=20 ∧ 15+10+5=30 ∧ 2*(4+4)=2*(4*2) := by decide

-- audit
#print axioms twoForks
#print axioms arms
#print axioms boundary
end Study509

namespace Study510

theorem overlap (e c : Nat) (a : e+c=1) : 2*e+c≤2 := by omega
theorem pack (x t : Nat) (a : 2*t≤57) (b : 57*57≤x+2*t) : 3193≤x := by omega
theorem sign (x y : Int) (a : x≤56) (b : y≤56) (s : x+y=57) :
    0<x ∧ 0<y := by omega
theorem sides (a b : Nat) (s : a+b=57) (h : a≤b) : a≤28 ∧ 29≤b := by omega

-- audit
#print axioms overlap
#print axioms pack
#print axioms sign
#print axioms sides
end Study510

namespace Study511

theorem stars (k : Nat) (h : 56*k=3192) : k=57 := by omega
theorem dimension (m n x y : Nat) (a : m+1=n+x+y) (b : x=y) : m+1=n+2*x := by omega
theorem nonsquare (n : Nat) : n*n≠229 := by
  by_cases h : n≤15
  · have w := Nat.mul_le_mul h h
    omega
  · have a : 16≤n := by omega
    have w := Nat.mul_le_mul a a
    omega

-- audit
#print axioms stars
#print axioms dimension
#print axioms nonsquare
end Study511

namespace Study512

theorem squares : ∀ n : Fin 16, ∀ a : Fin 29, 2≤a.val →
    4*a.val+n.val^2=229 → a.val=15 ∨ a.val=27 := by decide
theorem rootLimit (n a : Nat) (e : n*n+4*a=229) : n≤15 := by
  by_cases h : n≤15
  · exact h
  · have l : 16≤n := by omega
    have u := Nat.mul_le_mul l l
    omega
theorem ranges (a b g k : Nat) (u : a+b=57) (s : g+k=57)
    (x : g≤a) (v : a≤28) : b≤k ∧ 29≤k := by omega

-- audit
#print axioms squares
#print axioms rootLimit
#print axioms ranges
end Study512

namespace Study513

theorem cap (m p q : Nat) (a : 29*q≤m)
    (s : (15*p=m ∧ 42*q=m) ∨ (27*p=m ∧ 30*q=m) ∨ p=q) :
    (15*p=m ∧ 42*q=m → 837*q+351*(p-q)≤35*m) ∧
    (27*p=m ∧ 30*q=m → 837*q+165*(p-q)≤35*m) ∧
    (p=q → 837*q≤35*m) := by
  rcases s with h|h|h <;> omega
theorem costs : 42*16+15*11=837 ∧ 229<16^2 ∧ 229-4*29<11^2 := by decide
theorem force (t : Int) (x : t-1695=40*3192) (y : t≤35*3192) : False := by omega

-- audit
#print axioms cap
#print axioms costs
#print axioms force
end Study513

namespace Study514

theorem palette (p q h : Nat) (a : p≤1 ∧ q≤1) (e : p+q=h+1) :
    (p=1 ∨ q=1) ∧ (h=1 ↔ p=1 ∧ q=1) := by omega
theorem size (m : Nat) (a : 56+m≤3192) : m<56*1485 := by omega
theorem sheet (k m : Nat) (a : m=3080*k) (b : 0<m) (c : m≤3136) :
    k=1 ∧ m=3080 := by omega

-- audit
#print axioms palette
#print axioms size
#print axioms sheet
end Study514

namespace Study515

theorem residual (s t : Nat) (x : 56*s+3080*t=3192) (h : 1≤t) : t=1 ∧ s=2 := by omega
theorem color {α : Type} (u v e : α) (x : e=u ∨ e=v) (y : e≠u) : e=v := x.resolve_left y
theorem collision {I A : Type} (f g : I → A) (i j : I) (x : i≠j)
    (a : f i=f j) (b : g i=g j)
    (unique : ∀ p q, f p=f q → g p=g q → p=q) : False := x (unique i j a b)

-- audit
#print axioms residual
#print axioms color
#print axioms collision
end Study515

namespace Study516

theorem pair (x : Int) (a : -2≤100*(4+2*x)) : -2≤x := by omega
theorem test (c : Int) (a : 1≤c) (b : -9≤100*(2-4*c)) : False := by omega
theorem coupling (a b t : Int) (x : a=57) (y : b=57)
    (z : t=a+b) : t≠0 := by omega

-- audit
#print axioms pair
#print axioms test
#print axioms coupling
end Study516

namespace Study517

theorem merge (a b : Nat) : 1+a+b≤(1+a)*(1+b) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
  omega
theorem path (n : Nat) : 2*(n+2)-(n+1)=n+3 := by omega
theorem fork (c : Nat) : 2*(c+1)+2*(c+1)+4=4*(c+1)+4 := by omega
theorem small (c : Nat) (x : 2≤c ∧ c≤4) :
    1≤5-c ∧ 5-c≤3 ∧ 3*(c+1)+2*(c+1)+6=6*(c+1)+(5-c) := by omega

-- audit
#print axioms merge
#print axioms path
#print axioms fork
#print axioms small
end Study517

namespace Study518

theorem tree (n c s : Nat) (a : n≤10) (b : c+2≤2*n)
    (h : s+27*n≤10*n+27*c) : s≤316 := by omega
theorem linear (n : Nat) (a : n≤6) : 32*n≤316 := by omega
theorem at350 : 316*350^9+701^10 < 350^10+700^10+10*700^9 := by decide
theorem kernel (u : Int) (x : u=2*2+4*(-1)) : u=0 := by omega

-- audit
#print axioms tree
#print axioms linear
#print axioms at350
#print axioms kernel
end Study518

namespace Study519

def weighted (d : Nat) : Nat :=
  220*d^9+1287*d^8+3432*d^7+5005*d^6+4368*d^5+2380*d^4+816*d^3+171*d^2+20*d+1
theorem at226 : weighted 226 + 365569092235232827051 = 226^10 := by decide
theorem at225 : 225^10 ≤ weighted 225 := by decide
theorem small : 453^6 < 452^6+226^6 := by decide
theorem sign (u q v : Int) (x : q ≤ -347603700728035650405376)
    (y : u ≤ 347238131635800417578325) (z : v=q+u) : v<0 := by omega

-- audit
#print axioms at226
#print axioms at225
#print axioms small
#print axioms sign
end Study519

namespace Study520

theorem diag (s b c : Int) (a : 56≤s) (e : b=58-s) (p : b=2*c)
    (l : -1≤226*b) (h : b=0 → ∃ u : Int, 1≤u ∧ -5≤226*(2-4*u)) : b=2 ∧ s=56 := by
  by_cases x : b=0
  · obtain ⟨u,hu,hv⟩ := h x
    omega
  · omega
theorem term (x : Int) : 0 ≤ x*(x-1) := by
  by_cases p : x≤0
  · exact Int.mul_nonneg_of_nonpos_of_nonpos p (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)
theorem binary (l : List Int) (h : (l.map (fun x => x*(x-1))).sum = 0) :
    ∀ x ∈ l, x=0 ∨ x=1 := by
  have nonneg (w : List Int) : 0 ≤ (w.map (fun x => x*(x-1))).sum := by
    induction w with
    | nil => decide
    | cons a w ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Int.add_nonneg (term a) ih
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons] at h
    have n := nonneg l
    have m := term a
    have k : a*(a-1)=0 := by omega
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rcases Int.mul_eq_zero.mp k with h0|h1 <;> omega
    · exact ih (by omega) x hx
theorem rounding : 3192<3500^2 ∧ 229*25<4*38^2 ∧
    (76*3500+5)*226<5*3500^2 ∧ (76*5500+5)*350<5*5500^2 := by decide

-- audit
#print axioms diag
#print axioms term
#print axioms binary
#print axioms rounding
end Study520

namespace Joint
open Study503

-- Sum of rowwise integer defects equals square sum minus row sum.
theorem defect (l : List Int) :
    (l.map (fun x => x*(x-1))).sum = sq l - l.sum := by
  induction l with
  | nil => decide
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, sq, ih]
    rw [Int.mul_sub, Int.mul_one]
    omega

theorem parity (l : List Int) : ∃ k : Int, sq l - l.sum = 2*k := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons x l ih =>
    obtain ⟨k,hk⟩ := ih
    simp only [sq,List.sum_cons]
    have even : x=2*(x/2) ∨ x=2*(x/2)+1 := by omega
    rcases even with h|h
    · have p := congrArg (fun y => y*x) h
      simp only [Int.mul_assoc] at p
      exact ⟨k+(x/2)*x-x/2,by omega⟩
    · have p := congrArg (fun y => y*x) h
      simp only [Int.add_mul,Int.mul_assoc,Int.one_mul] at p
      exact ⟨k+(x/2)*x,by omega⟩

-- Only scalar consequences of the two Rayleigh tests are hypotheses.
theorem row (l : List Int) (s : l.sum=56)
    (a : -1≤226*(58-sq l))
    (b : 58-sq l=0 → ∃ u : Int, 1≤u ∧ -5≤226*(2-4*u)) :
    sq l=56 ∧ ∀ x ∈ l, x=0 ∨ x=1 := by
  have bound (v : List Int) : v.sum ≤ sq v := by
    induction v with
    | nil => decide
    | cons x v ih =>
      have h := Study520.term x
      simp only [Int.mul_sub,Int.mul_one] at h
      simp only [List.sum_cons,sq]
      omega
  obtain ⟨k,hk⟩ := parity l
  have h := bound l
  have t := Study520.diag (sq l) (58-sq l) (1-k) (by omega) rfl (by omega) a b
  exact ⟨t.2,Study520.binary l (by rw [defect]; omega)⟩

-- A bound on the scaled increment, retaining the common extremal tree.
theorem detAt226 (det increment shifted : Int) (a : det ≤ -1)
    (b : increment ≤ (Study519.weighted 226 : Int))
    (c : shifted = 226^10*det + increment) : shifted < 0 := by
  have w : (Study519.weighted 226 : Int) = 347238131635800417578325 := by decide
  have v : (226:Int)^10 = 347603700728035650405376 := by decide
  rw [v] at c
  exact Study519.sign increment (347603700728035650405376*det) shifted
    (by omega) (by omega) c

-- Each nonstar is a positive cover of a 3080-edge base after the size sieve.
theorem componentCount (s k m : Nat) (a : 56*s+m=3192)
    (b : 0<s) (p : m=3080*k) :
    (m=0 ∧ s=57) ∨ (m=3080 ∧ s=2 ∧ k=1) := by
  by_cases h : m=0
  · exact Or.inl ⟨h,Study511.stars s (by omega)⟩
  · have t := Study514.sheet k m p (by omega) (by omega)
    have r := Study515.residual s k (by omega) (by omega)
    exact Or.inr ⟨t.2,r.2,r.1⟩

#print axioms defect
#print axioms parity
#print axioms row
#print axioms detAt226
#print axioms componentCount
end Joint

