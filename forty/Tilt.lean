import Control
import States
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Packed
noncomputable section

def response (a b c d x y : ℝ) := a+b*x-c*y+d*x*y

def mixed (n : ℕ) (f g h : Edge) (p q r : ℝ) :=
  p*(1-q)*(1-r)*saving n (table n [f]) +
  (1-p)*q*(1-r)*saving n (table n [g]) +
  p*q*(1-r)*saving n (table n [g,f]) +
  (1-p)*(1-q)*r*saving n (table n [h]) +
  p*(1-q)*r*saving n (table n [h,f]) +
  (1-p)*q*r*saving n (table n [h,g]) +
  p*q*r*saving n (table n [h,g,f])

theorem conditioning (n : ℕ) (f g h k : Edge) {p q : ℝ} (r : ℝ) (hp : p<1) (hq : q<1) :
    let v := diff (active n f g h) (active n f g k)
    mixed n f g h p q r - mixed n f g k p q r =
    r*(1-p)*(1-q)*response v.a v.b (-v.c) v.d (odds p) (odds q) := by
  have m : (1:ℝ)-p ≠ 0 := by linarith
  have l : (1:ℝ)-q ≠ 0 := by linarith
  simp only [mixed,active,diff,response,Int.cast_sub,Int.cast_natCast,odds]
  field_simp
  ring

theorem boundary {a b c d x y : ℝ} (ha : 0<a) (hb : 0<b) (hx : 0<x) (hy : 0<y) :
    response a b c d x y < 0 ↔ d*x<c ∧ (a+b*x)/(c-d*x)<y := by
  have s : 0<a+b*x := by positivity
  have id : response a b c d x y = a+b*x-y*(c-d*x) := by unfold response;ring
  rw [id,sub_neg]
  constructor
  · intro q
    have m := pos_of_mul_pos_right (s.trans q) hy.le
    exact ⟨sub_pos.mp m,(div_lt_iff₀ m).mpr q⟩
  · rintro ⟨h,k⟩
    exact (div_lt_iff₀ (sub_pos.mpr h)).mp k

theorem increasing {a b c d x z : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (h : x<z) (k : d*z<c) : (a+b*x)/(c-d*x)<(a+b*z)/(c-d*z) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr ((mul_lt_mul_of_pos_left h hd).trans k)) (sub_pos.mpr k)]
  linarith [mul_pos (show 0<a*d+b*c by positivity) (sub_pos.mpr h)]

def loss (a b c d t : ℝ) := ∃ x : ℝ, 0<x ∧ response a b c d x (t*x) < 0

theorem square (a b c d t x : ℝ) :
    4*(t*d)*response a b c d x (t*x) =
      (2*(t*d)*x-(t*c-b))^2 + 4*(t*d)*a - (t*c-b)^2 := by
  unfold response;ring

theorem criterion {a b c d t : ℝ} (ha : 0<a) (hd : 0<d) (ht : 0<t) :
    loss a b c d t ↔ b<t*c ∧ 4*(t*d)*a < (t*c-b)^2 := by
  have h : 0<4*(t*d) := by positivity
  constructor
  · rintro ⟨x,hx,u⟩
    constructor
    · by_contra! k
      unfold response at u
      linarith [mul_le_mul_of_nonneg_right k hx.le,show 0<d*x*(t*x) by positivity]
    · linarith [square a b c d t x,mul_neg_of_pos_of_neg h u,sq_nonneg (2*(t*d)*x-(t*c-b))]
  · rintro ⟨q,u⟩
    let x := (t*c-b)/(2*(t*d))
    have m : 0<2*(t*d) := by positivity
    have z : 2*(t*d)*x-(t*c-b)=0 := sub_eq_zero.mpr (mul_div_cancel₀ _ m.ne')
    refine ⟨x,div_pos (sub_pos.mpr q) m,?_⟩
    have id := square a b c d t x
    rw [z] at id
    by_contra! k
    linarith [mul_nonneg h.le k]

def critical (a b c d : ℝ) :=
  ((Real.sqrt (a*d)+Real.sqrt (a*d+b*c))/c)^2

theorem cutoff {a b c d t : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (ht : 0<t) :
    loss a b c d t ↔ critical a b c d < t := by
  let u := Real.sqrt (a*d)
  let v := Real.sqrt (a*d+b*c)
  let s := Real.sqrt t
  have hu : 0<u := Real.sqrt_pos.mpr (by positivity)
  have hv : 0<v := Real.sqrt_pos.mpr (by positivity)
  have hs : 0<s := Real.sqrt_pos.mpr ht
  have U : u^2=a*d := Real.sq_sqrt (by positivity)
  have V : v^2=a*d+b*c := Real.sq_sqrt (by positivity)
  have S : s^2=t := Real.sq_sqrt ht.le
  have uv : u<v := by nlinarith [mul_pos hb hc]
  have pos : 0 < c*s-u+v := by linarith [mul_pos hc hs]
  have eq : c*((t*c-b)-2*s*u) = (c*s-u-v)*(c*s-u+v) := by
    rw [← S]
    linarith only [U,V]
  have l : 0<2*s*u := by positivity
  have e : (2*s*u)^2=4*(t*d)*a := by rw [mul_pow,mul_pow,S,U];ring
  have i : (b<t*c ∧ 4*(t*d)*a < (t*c-b)^2) ↔ 2*s*u < t*c-b := by
    rw [← e]
    constructor
    · rintro ⟨h,k⟩;nlinarith
    · intro h
      exact ⟨by linarith,by nlinarith⟩
  have j : 2*s*u < t*c-b ↔ (u+v)/c < s := by
    rw [← sub_pos,← mul_pos_iff_of_pos_left hc,eq,mul_pos_iff_of_pos_right pos,div_lt_iff₀ hc]
    constructor <;> intro h <;> linarith
  rw [criterion ha hd ht,i,j]
  change (u+v)/c<s ↔ ((u+v)/c)^2<t
  rw [← S]
  have k : 0<(u+v)/c := by positivity
  constructor <;> intro h <;> nlinarith

#print axioms conditioning
#print axioms boundary
#print axioms increasing
#print axioms criterion
#print axioms cutoff
end
end Packed
