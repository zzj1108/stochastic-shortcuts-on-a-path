import Std
namespace Study481

theorem split (a b c m t : Nat) (e : a+b+c+m+t=1) :
    (a+b+c=1 → m=0 ∧ t=0) ∧ (a+b+c=0 → m+t=1) := by omega
theorem row (r c m : Nat) (h : m+r+c=1) : (m=1 ↔ r+c=0) := by omega
theorem order : 3+2*56+55+56*55=3250 ∧ 54+3=57 ∧ 56+1=57 := by decide

end Study481
namespace Study482

theorem alternatives (x y z : Nat) (a : x≤y) (b : y≤z) (c : z≤56)
    (s : x+y+z=166) : (x=54 ∧ y=56 ∧ z=56) ∨ (x=55 ∧ y=55 ∧ z=56) := by omega
theorem three (k : Nat) (a : 41*k≤163) (b : 163≤55*k) : k=3 := by omega
theorem cutoff (m : Nat) (h : m≤3+3 ∨ 52≤m) : (7≤m ↔ 52≤m) := by omega
theorem clique (a b c n : Nat) (x : a≤3) (y : b≤3) (z : c≤3) (s : n+2=a+b+c) : n≤7 := by omega

end Study482
namespace Study483

theorem test : ∀ h : Fin 58, (108*h.val)%55=0 → (3080+54*h.val)%56=0 → h.val=0 := by decide
theorem eliminate (b h j k : Nat) (a : 54*h=b) (c : 55*j+2*b=6160)
    (d : 56*k=3080+b) : b=0 ∧ h=0 ∧ j=112 ∧ k=55 := by
  have t : h<58 := by clear d; omega
  have w : (108*h)%55=0 := by
    have q : 108*h=55*(112-j) := by clear d; omega
    rw [q, Nat.mul_mod_right]
  have v : (3080+54*h)%56=0 := by rw [a, ←d, Nat.mul_mod_right]
  have zero : h=0 := test ⟨h,t⟩ w v
  subst h
  simp at a
  subst b
  omega
theorem matching (m n : Nat) (a : n+1=55) (b : m+2*n+2=112) : m=2 := by omega
theorem factors : 55*112=2*3080 ∧ 55*56=3080 := by decide

end Study483
namespace Study484

theorem entry (s t c b i : Int) (a : 55-s-t=c+54*b-55*i) :
    s+t=55+55*i-54*b-c := by omega
theorem codegree (s t c : Nat) (a : s+t+c+54=55) : c≤1 := by omega
theorem noTriangle (x y z n : Nat) (a : x≤1 ∧ y≤1 ∧ z≤1)
    (b : 3*55≤n+x+y+z) (c : n≤112) : False := by omega

end Study484
namespace Study485

theorem mixed (a b t : Nat) (h : a+b+t=55) (l : t≤1)
    (x : a+53≤55) (y : b+53≤55) : False := by omega
theorem intersect (a b u v : Nat) (x : 54≤a) (y : 54≤b)
    (h : a+b=u+v) (z : u≤55) : 53≤v := by omega
theorem equalSides (a b : Nat) (n : a+b=112) (h : 55*a=55*b) : a=56 ∧ b=56 := by omega
theorem identify (x y : Nat) (a : x+y=56) (h : y=2) : x=54 := by omega

end Study485
namespace Study486

theorem normGap (a b : Nat) (h : b=54*a) (e : 11664*a≤110*b) : a=0 := by omega
theorem strictGap : 108^2=11664 ∧ 110*54=5940 ∧ 5940<11664 := by decide
theorem cell (r c x y : Nat) (a : r≤1) (b : c≤1)
    (h : r+c+2*(x+y)=2) : r+x+y=1 ∧ c+x+y=1 := by omega
theorem correction (k : Nat) (h : 56*k=2*54+2*2) : k=2 := by omega

end Study486
namespace Study487

theorem minima (c s : Nat) (a : s≤2) (b : c+s=56 ∨ c+s=6) :
    (c=54 ∨ c=4 ↔ s=2) ∧ (c=54 ∨ c=55 ∨ c=56 ∨ c=4 ∨ c=5 ∨ c=6) := by omega
theorem split (n p : Nat) (h : 2*n+2*p=3080) : n+p=1540 ∧ (p=0 ↔ n=1540) := by omega
theorem globalCount (s t p : Nat) (a : s+t=5187000*1540) (b : s=30*p) :
    t+30*p=7987980000 := by omega

end Study487
namespace Study488

theorem four (n r : Nat) (u : 4*53≤n+r) (b : r≤6*8) (c : n≤163) : False := by omega
theorem uniqueClass (a b c d : Nat) (v : 52≤d) (w : d≤72)
    (x : 37≤a) (y : 37≤b) (z : c≤24) : 3*8+c<d ∧ d+1<a+b := by omega
theorem sizes (a b c : Nat) (h : a+b+c=163) (x : a≤55) (y : b≤55) (z : c≤55) :
    53≤a ∧ 53≤b ∧ 53≤c := by omega
theorem large (a b c : Nat) (h : a≤8 ∧ b≤8 ∧ c≤8) : a+b+c+1<26 := by omega

end Study488
namespace Study489

theorem gram : 2*(55-1)=108 ∧ 2*(55+1)=112 := by decide
theorem rest (a b : Nat) (d : a+b+1+55+55+54=3080)
    (t : 54+7*a=110+54+8*b) : a=1562 ∧ b=1353 := by omega
def gap (x : Int) := 53-x-x*x
theorem transform : gap (-2)=51 ∧ gap 0=53 ∧ gap (-1)=53 ∧
    gap 7= -3 ∧ gap (-8)= -3 ∧ gap 54+3080=163 := by decide

end Study489
namespace Study490

def moment (k : Nat) : Int :=
  54^k+55*(-2)^k+55*0^k+54*(-1)^k+1562*7^k+1353*(-8)^k
theorem moments : moment 0=3080 ∧ moment 1=0 ∧ moment 2=3080*54 ∧ moment 3=0 ∧
    moment 4=3080*54*107 := by decide
theorem square (c : Nat) (h : 2≤c) : c<c*c := by
  have a := Nat.mul_le_mul_left c h
  omega
theorem certificate : 6*3080=166*110+220 ∧ 54*2=108 ∧ 6+159=163+2 := by decide
theorem threshold (c s : Int) (a : 0≤4-2*s) (b : 0≤4+2*s) :
    (s=56-c → 54≤c ∧ c≤58) ∧ (s=6-c → 4≤c ∧ c≤8) := by omega

end Study490
namespace Study491

theorem transform (d s : Int) (a : d+s=53) : 40*d+121=2241-40*s ∧ 213-4*d=1+4*s := by omega
theorem constants : 947*3080=6641*439+1361 ∧ 947+121*213=160*163+640 ∧
    947+40*213=8983+4*121 := by decide
theorem ranges (c q : Int) (l : -640≤q) (u : q≤640) :
    (q=8983-160*c → 53≤c ∧ c≤60) ∧ (q=947-160*c → 2≤c ∧ c≤9) := by omega
theorem returnBound (t : Int) (h : t= -2 ∨ t=0 ∨ t= -1 ∨ t=7 ∨ t= -8) :
    t*t+t≤56 := by
  rcases h with a|a|a|a|a <;> subst t <;> decide

end Study491
namespace Study492

theorem deficit (b : Nat) : 2*b≤b*b+b := by
  by_cases h : b=0
  · simp [h]
  have a := Nat.mul_le_mul_left b (show 1≤b by omega)
  omega
theorem diagonal (b q d : Int) (a : 163+2*b≤d)
    (h : q=947+25773-160*d) (p : 0≤q) : b≤2 ∧ q≤640-320*b := by omega
theorem offDiagonal (a b c d q : Int) (l : a≤2 ∧ b≤2) (u : -a-b≤c)
    (p : q=947+8036*d-160*c) (r : -640≤q) : 0≤d := by omega

end Study492
namespace Study493

theorem constantFamily {I A : Type} (f g : I → A) (op : A → A → A) (v : A)
    (third : ∀ i j : I, ∃ k, i≠k ∧ j≠k)
    (cancel : ∀ x y z, op x z=op y z → x=y)
    (h : ∀ i j, i≠j → op (f i) (g j)=v) : ∀ i j, f i=f j := by
  intro i j
  obtain ⟨k, a, b⟩ := third i j
  exact cancel _ _ (g k) ((h i k a).trans (h j k b).symm)
theorem generate (c a b x y h s : Int) (n : s=c-a-b-x-y-h) :
    s+(a+y+h)=c-b-x := by omega
theorem rankCount : 55+55+54+1=165 := by decide

end Study493
namespace Study494

theorem sizeCases : ∀ n : Fin 57, 0<n.val → 56%n.val=0 →
    n.val=1 ∨ n.val=2 ∨ n.val=4 ∨ n.val=7 ∨ n.val=8 ∨ n.val=14 ∨ n.val=28 ∨ n.val=56 := by decide
theorem sylow (n k : Nat) (p : n=7*k+1) (h : n≤8) :
    n=1 ∨ n=8 := by omega
theorem exhaust (a b : Nat) (x : a=8*6) (y : a+b=56) : b=8 := by omega

end Study494
namespace Study495

theorem oneColor (e t n u d : Nat) (x : u≤n) (y : u+d=56)
    (z : u+2*d+t≤e) : 112+t≤e+n := by omega
theorem sumBound (e a s : Nat) (h : 112*(56-s)+a≤56*e)
    (p : e≤2*a) : 224*(56-s)≤111*e := by omega
theorem seven (e : Nat) (x : 224*(56-8)≤111*e) : 97≤e := by omega

end Study495
namespace Study496

theorem binaryCut (e a : Nat) (x : 57≤e) (y : e=4*a) : 60≤e := by omega
theorem exact (u v z : Nat) (x : 4*u+2*v=30) (y : u+v+z=28) :
    2*u+v=15 ∧ 13≤z := by omega
theorem project (e : Nat) (h : 7*60≤4*e) : 105≤e := by omega
theorem frequency (n b : Nat) (u : n+b=105) (w : 4*n+2*b=4*60) : n=15 := by omega

end Study496
namespace Study497

theorem cube (a b c d u l i : Int) (x : b=53*i+1-d-a)
    (y : c=53*a+54-b-(3-u-l-3*a)) :
    c=57*a+50-53*i+d+u+l := by omega
theorem identify (u c t : Nat) (x : (c=0 ∧ u=1) ∨ (c=1 ∧ u≤2))
    (y : t=51+u+c) : 52≤t ∧ t≤54 ∧ (t=54 ↔ c=1 ∧ u=2) := by omega
theorem twoRegular (x y : Nat) (h : x+2*y=2) :
    (x=2 ∧ y=0) ∨ (x=0 ∧ y=1) := by omega

end Study497
namespace Study498

theorem single : 3080*8225118=25333363440 ∧
    6*(8225118-54*5778+54^3/3)=47793564 := by decide
theorem double : 25333363440-2*47793564+6*54^2=25237793808 ∧
    2*107^2>17496 ∧ 6*(2*2759+50^2-108)>17496 := by decide
theorem detect (s : Nat) (a : s=52 ∨ s=53 ∨ s=54) :
    (6*s*s=17496 ↔ s=54) := by
  rcases a with h|h|h <;> subst s <;> decide

end Study498
namespace Study499

theorem gaps (t a b : Int) (l : 53≤t) (h : 53*53≤a) (k : b≥53^3) :
    -a-2*t-1 < -a-2*t ∧ -a-2*t < -a-t+1 ∧ -a-t+1 < -a+2 ∧ -a+2 < 0 ∧
    0<t+1 ∧ t+1<2*(t+1) ∧ 2*(t+1)<b+3*a+2*t := by omega
theorem tableCount (p : Int) :
    166320+(81620+p)+(3080-2*p)+p+(4242700-p)+(163240+2*p)+(1540-p)+83160 =
    4741660 := by omega
def levels (p : Nat) := 5 + (if 2*p<3080 then 1 else 0) +
    (if 0<p then 1 else 0) + (if p<1540 then 1 else 0)
theorem casesOf (p : Nat) (h : p≤1540) :
    (levels p=6 ↔ p=1540) ∧ (levels p=7 ↔ p=0) ∧
    (levels p=8 ↔ 0<p ∧ p<1540) := by
  unfold levels
  split <;> split <;> split <;> omega

end Study499
namespace Study500

theorem sandwich (p a b u : Nat) (t : 30*p=1540*a+u)
    (x : b≤u) (y : u≤1537*b) :
    1540*a+b≤30*p ∧ 30*p≤1540*a+1537*b := by omega
theorem largeCut (s : Nat) (a : 4≤s) (b : s≤1625) : 12756≤s*(3193-s) := by
  have h := Nat.mul_le_mul_left (s-4) (show 4≤3193-s by omega)
  have e : (s-4)*(3193-s)+4*(3193-s)=s*(3193-s) := by
    rw [←Nat.add_mul, Nat.sub_add_cancel a]
  omega
theorem smallCut (b : Nat) (h : 3*3247≤b+167 ∨ 3*3190+55*54/2≤b ∨
    2*3248+2*1596≤b+114) : 9574≤b := by omega
theorem extremes (a z b p : Nat) (t : a+z+b=5187000) (x : b=0)
    (y : 0<a → 0<z → 9574≤b) (l : 1540*a+b≤30*p) (u : 30*p≤1540*a+1537*b) :
    (a=0 ∧ p=0) ∨ (z=0 ∧ p=266266000) := by omega

end Study500
namespace Joint
-- Off-diagonal consequences of the polynomial certificate.
theorem recover (x y d v q : Int)
    (i : x≤2 ∧ y≤2) (w : -x-y≤v)
    (eq : q=947+8036*d-160*v) (bounds : -640≤q ∧ q≤640) (simple : d≤1) :
    (d=1 ∧ 53≤v ∧ v≤60) ∨ (d=0 ∧ 2≤v ∧ v≤9) := by
  have a := Study492.offDiagonal x y v d q i w eq bounds.1
  have b := Study491.ranges v q bounds.1 bounds.2
  omega

-- Detect the radius class and the presence of local copies together.
theorem radius (p : Nat) (cap : p≤1540) :
    (Study499.levels p≠7 ↔ 0<p) ∧ (Study499.levels p=8 → 1≤p ∧ p≤1539) := by
  have h := Study499.casesOf p cap
  omega

-- The three categories are counted directly from a list of local copy counts.
def tally (k : Nat) (ps : List Nat) := (ps.filter (fun p => Study499.levels p == k)).length
theorem collect (ps : List Nat) (cap : ∀ p ∈ ps, p=1540 ∨ p≤1537) :
    1540*tally 6 ps+tally 8 ps≤ps.sum ∧ ps.sum≤1540*tally 6 ps+1537*tally 8 ps := by
  induction ps with
  | nil => simp [tally]
  | cons p l ih =>
    have a := cap p (by simp)
    have b := ih (fun i h => cap i (by simp [h]))
    have c := Study499.casesOf p (by omega)
    have cases : p=0 ∨ p=1540 ∨ (0<p ∧ p≤1537) := by omega
    unfold tally at *
    rcases cases with z|z|z
    · have r := c.2.1.mpr z
      simp only [List.filter_cons, r, List.sum_cons] 
      simp at *
      omega
    · have r := c.1.mpr z
      simp [r]
      omega
    · have r := c.2.2.mpr (by omega)
      simp [r]
      omega

#print axioms recover
#print axioms radius
#print axioms collect
end Joint

