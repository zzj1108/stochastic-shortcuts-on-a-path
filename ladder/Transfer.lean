import Stability
import Signs
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Ladder
noncomputable section
variable {t m n e : ℤ} {x : ℝ} {u v : Layout}

def within (m : ℤ) (u : Layout) (n : ℤ) (v : Layout) (b : ℤ) :=
  single m u≤single n v+3*b ∧ double m u≤double n v+3*b ∧ triple m u≤triple n v+b

theorem grow (hm : 0≤m) (h : m≤n) (v : Layout) :
    within n v m v ((n-m)*n^2) := by
  unfold within single double triple
  exact ⟨by linarith only [(extended [v.f] hm h).2,(extended [v.g] hm h).2,(extended [v.h] hm h).2],
    by linarith only [(extended [v.f,v.g] hm h).2,(extended [v.f,v.h] hm h).2,(extended [v.g,v.h] hm h).2],
    (extended _ hm h).2⟩

theorem perturb (hm : 0≤m) (h : m≤n) (d : 0≤e) (f : close e u v) :
    within m u n v (16*e*m^2) := by
  obtain ⟨a,b,c⟩ := compare d hm f
  unfold within single double triple at *
  exact ⟨by linarith only [a,(extended [v.f] hm h).1,(extended [v.g] hm h).1,(extended [v.h] hm h).1],
    by linarith only [b,(extended [v.f,v.g] hm h).1,(extended [v.f,v.h] hm h).1,(extended [v.g,v.h] hm h).1],
    by linarith only [c,(extended [v.f,v.g,v.h] hm h).1]⟩

theorem spend {b : ℤ} (g : within m u n v b) (d : 0≤b) (l : 0≤x) :
    fuel m u x ≤ fuel n v x+3*b*(1+x)^2 := by
  obtain ⟨s,r,k⟩ := g
  have a : (single m u:ℝ) ≤ single n v+3*(b:ℝ) := by exact_mod_cast s
  have y : (double m u:ℝ) ≤ double n v+3*(b:ℝ) := by exact_mod_cast r
  have z : (triple m u:ℝ) ≤ triple n v+(b:ℝ) := by exact_mod_cast k
  have j : (0:ℝ)≤b := by exact_mod_cast d
  unfold fuel
  linarith only [a,mul_le_mul_of_nonneg_right y l,mul_le_mul_of_nonneg_right z (sq_nonneg x),
    mul_nonneg j l,mul_nonneg j (sq_nonneg x)]

theorem budget (p : 0≤m) (s : m≤n) (d : 0≤e) (g : n≤321*t)
    (w : 1100*(16*e+(n-m))≤t) :
    3*(16*e*m^2+(n-m)*n^2)≤300*t^3 := by
  have a : 0≤t := by omega
  have b : 16*e*m^2≤16*e*(321*t)^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by omega)
  have c : (n-m)*n^2≤(n-m)*(321*t)^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by omega)
  have f := mul_le_mul_of_nonneg_right w (sq_nonneg t)
  linarith only [b,c,f,show 0≤t^3 by positivity]

theorem transfer (p : 0≤m) (s : m≤n) (d : 0≤e) (g : n≤321*t)
    (w : 1100*(16*e+(n-m))≤t) (l : 0≤x) {a : Layout} (c : close e a u)
    (z : 300*(t:ℝ)^3*(1+x)^2<delta m a v x) : 0<delta n u v x := by
  have q : (3:ℝ)*(16*e*(m:ℝ)^2+((n:ℝ)-m)*(n:ℝ)^2)≤300*(t:ℝ)^3 := by
    exact_mod_cast budget p s d g w
  have r := spend (grow p s v) (mul_nonneg (sub_nonneg.mpr s) (sq_nonneg n)) l
  have i := spend (perturb p s d c) (by positivity) l
  push_cast at r i
  unfold delta at z ⊢
  linarith only [r,i,z,mul_le_mul_of_nonneg_right q (sq_nonneg (1+x))]

theorem margin (a : 100≤t) (l : 0≤x) : ∃ v, legal (320*t+2) v ∧
    300*(t:ℝ)^3*(1+x)^2<delta (320*t+2) (center t) v x := by
  have h : (100:ℝ)≤t := by exact_mod_cast a
  have k : 2≤t := by omega
  rcases le_total x 2 with u|u
  · exact ⟨_,legal_low k,by linarith only [wfirst h l u,formula_low k x]⟩
  rcases le_total x 16 with v|v
  · exact ⟨_,legal_mid k,by linarith only [wmiddle h u v,formula_mid k x]⟩
  · exact ⟨_,legal_high k,by linarith only [wlast h v,formula_high k x]⟩

theorem valid_lift (s : m≤n) {a : Edge} (v : valid m a) : valid n a :=
  ⟨v.1,v.2.1,v.2.2.trans_le s⟩
theorem legal_lift (s : m≤n) (v : legal m u) : legal n u :=
  ⟨valid_lift s v.1,valid_lift s v.2.1,valid_lift s v.2.2.1,v.2.2.2⟩

theorem tube (a : 100≤t) (s : 320*t+2≤n) (d : 0≤e) (g : n≤321*t)
    (w : 1100*(16*e+(n-(320*t+2)))≤t) (c : close e (center t) u)
    {p : ℝ} (h : 0<p) (k : p<1) : ¬optimal n u p := by
  have l := (odds_pos h k).le
  obtain ⟨v,f,z⟩ := margin a l
  exact reject h k (legal_lift s f) (transfer (by omega) s d g w l c z)

#print axioms margin
#print axioms tube
end
end Ladder
