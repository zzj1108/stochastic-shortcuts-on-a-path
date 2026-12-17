import Support17
import Separate17
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
variable {a b c d : ℝ}

theorem mid_cost17 (e : area base=1/3) (l : 0≤a) (h : a≤b) (r : b≤501/1000) :
    2372/10^4 ≤ single (a,b) := by
  rw [single17 e (show valid (a,b) from ⟨l,h,by linarith⟩)]
  have f:=(outer17 (show a≤1 by linarith)).2.1
  have g:=(inner17 (show b-a≤1 by linarith)).2.1
  have z : 0≤(501/1000-b)*(b+501/1000-2/3*(b^2+501/1000*b+(501/1000)^2)-2573/10^4):=by
    apply mul_nonneg (by linarith)
    linarith only [mul_nonneg (show 0≤b by linarith) (sub_nonneg.mpr r),l,h]
  unfold tails17 at *
  linarith only [f,g,z]

theorem through17 (e : area base=1/3) (v : valid (a,b)) (h : single (a,b)<2372/10^4) :
    a<499/1000 ∧ 501/1000<b := by
  simp only [valid] at v
  obtain ⟨l,o,r⟩:=v
  constructor
  · by_contra! g
    have q:=mid_cost17 (a:=1-b) (b:=1-a) e (by linarith) (by linarith) (by linarith)
    have w : single (a,b)=single (1-b,1-a) := by
      rw [single_formula l o r,single_formula (show 0≤1-b by linarith)
        (show 1-b≤1-a by linarith) (show 1-a≤1 by linarith)]
      unfold gain
      ring
    exact (not_le.mpr h) (w.symm ▸ q)
  · exact lt_of_not_ge fun z=>not_le.mpr h (mid_cost17 e l o z)

theorem double17 (e : area base=1/3) (va : valid (a,b)) (vb : valid (c,d))
    (k f g : ℝ) (li : ∀ x : ℝ, x≤1 → k*x-f≤tails17 x)
    (mi : ∀ x : ℝ, x≤1 → k*x-g≤gap17 x) (u : c≤b) :
    1/3+k*(1+(b-c))-2*(f+g)-(b-c)/2+(b-c)^3/6 ≤ single (a,b)+single (c,d) := by
  rw [single17 e va,single17 e vb]
  simp only [valid] at va vb
  obtain ⟨l,i,r⟩:=va
  obtain ⟨t,j,v⟩:=vb
  have z : 1/3-(b-c)/2+(b-c)^3/6≤tails17 (1-b)+tails17 c:=by
    unfold tails17
    linarith only [mul_nonneg (sub_nonneg.mpr u) (sq_nonneg (1-b-c))]
  linarith only [z,li a (by linarith),mi (b-a) (by linarith),mi (d-c) (by linarith),
    li (1-d) (by linarith)]

theorem split_floor17 (e : area base=1/3) (va : valid (a,b)) (vb : valid (c,d)) :
    47488/10^5-2427/10^4*max 0 (b-c)≤single (a,b)+single (c,d) ∧
    (b-c≤19/100 → 4329/10^4≤single (a,b)+single (c,d)) := by
  rcases le_total b c with u|u
  · have q:=separate_sum17 e va.1 va.2.1 u vb.2.1 vb.2.2
    rw [max_eq_left (sub_nonpos.mpr u)]
    constructor
    · linarith only [low_num17,q]
    · intro _;linarith only [low_num17,q]
  · rw [max_eq_right (sub_nonneg.mpr u)]
    constructor
    · have q:=double17 e va vb (2573/10^4) (18347/10^6) (39525/10^6)
        (fun _ x=>(outer17 x).2.1) (fun _ x=>(inner17 x).2.1) u
      linarith only [q,pow_nonneg (sub_nonneg.mpr u) 3]
    · intro t
      have q:=double17 e va vb (288/1000) (23349/10^6) (51283/10^6)
        (fun _ x=>(outer17 x).2.2) (fun _ x=>(inner17 x).2.2) u
      have f : 0≤(19/100-(b-c))*(212/1000-((b-c)^2+(b-c)*19/100+(19/100)^2)/6):=by
        apply mul_nonneg (by linarith)
        linarith only [t,mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr t)]
      linarith only [f,q]

theorem own_floor17 (e : area base=1/3) (va : valid (a,b)) :
    27962/10^5-2427/10^4*max 0 (b-a)≤single (a,b) ∧
    (b-a≤19/100 → 23764/10^5≤single (a,b)) := by
  simp only [valid] at va
  obtain ⟨l,i,r⟩:=va
  rw [max_eq_right (sub_nonneg.mpr i),single_formula l i r,e]
  unfold gain
  have f:=mul_nonneg (sub_nonneg.mpr i) (sq_nonneg (a+b-1))
  have t:=mul_nonneg (show 0≤1-(b-a) by linarith) (sq_nonneg (b-a))
  constructor
  · linarith only [f,t,sq_nonneg (b-a-31/100),sq_nonneg (b-a-3/10)]
  · intro o;linarith only [o,f,t,sq_nonneg (b-a)]

#print axioms through17
#print axioms split_floor17
#print axioms own_floor17
end
end LimitPath
