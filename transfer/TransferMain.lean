import ExcessMain
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace LimitPath
noncomputable section
namespace Transfer37
open Split33 Spread32 Budget35
def rates (x y z : ℝ) : Rate := fun i=>if i=0 then x else if i=1 then y else z
def mix (a b c f x y : ℝ) :=
  (1-x)*(1-y)*a+x*(1-y)*b+y*(1-x)*c+x*y*f
def noneC (u : Trio) (z : ℝ) := (1-z)/3+z*single (u 2)
def oneC (u : Trio) (z : ℝ) (i : Fin 3) := (1-z)*single (u i)+z*score u [i,2]
def bothC (u : Trio) (z : ℝ) := (1-z)*score u [0,1]+z*U u
theorem expand (u : Trio) (x y z : ℝ) :
    cost u (rates x y z)=mix (noneC u z) (oneC u z 0) (oneC u z 1) (bothC u z) x y := by
  change expected u x y z=_
  simp only [expected,bill,data,noneC,oneC,bothC,mix]
  ring

variable {x y z d a b c f : ℝ} {u : Trio}
theorem anchor_compare (w : Win u (rates x y z)) (h : 0<y) (g : y≤x)
    (s : x+y≤1) (l : 0≤z) (r : z≤1/10) :
    cost u (rates x y z) ≤ mix (noneC u z) (196/1000) (196/1000) (196/1000) x y := by
  let v : Trio := fun i=>if i=2 then u 2 else anchor
  have hv : v∈box 3 := by
    apply mem_of_valid
    intro i
    unfold v
    split
    · exact valid_of_mem w.1 2
    · exact anchor_valid
  apply (w.2 v hv).trans
  rw [expand,show noneC v z=noneC u z from rfl]
  have q : 0≤1-z:=by linarith
  have e (i : Fin 3) (hi : i≠2) : oneC v z i ≤196/1000:=by
    have t : single (v i)≤196/1000:=by unfold v;rw [if_neg hi];exact anchor_cap
    have m : score v [i,2]≤single (v i):=cheaper (by simp)
    unfold oneC
    linarith only [t,mul_le_mul_of_nonneg_left m l]
  have j : bothC v z≤196/1000:=by
    have f₁ : score v [0,1]≤single (v 0):=cheaper (u:=v) (l:=[0,1]) (i:=0) (by decide)
    have f₂ : U v≤single (v 0):=cheaper (u:=v) (l:=[0,1,2]) (i:=0) (by decide)
    rw [show single (v 0)=single anchor from rfl] at f₁ f₂
    unfold bothC
    linarith only [anchor_cap,mul_le_mul_of_nonneg_left f₁ q,mul_le_mul_of_nonneg_left f₂ l]
  have u₀ : 0≤x:=by linarith
  have u₁ : 0≤1-x:=by linarith
  have u₂ : 0≤1-y:=by linarith
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left (e 0 (by decide)) (mul_nonneg u₀ u₂),
    mul_le_mul_of_nonneg_left (e 1 (by decide)) (mul_nonneg h.le u₁),
    mul_le_mul_of_nonneg_left j (mul_nonneg u₀ h.le)]

theorem curvature (h : 0<y) (g : y≤x) (s : x+y≤1)
    (j : mix a b c f x y ≤ mix a (196/1000) (196/1000) (196/1000) x y)
    (k : a+2*f≥589/1000) (o : f≤196/1000) :
    1/1000≤a+f-2*min b c := by
  have xo : 0<x:=by linarith
  have y₁ : 0<1-y:=by linarith
  have x₁ : 0≤1-x:=by linarith
  have w : 0<x+y-2*x*y:=by linarith only [mul_pos xo y₁,mul_nonneg h.le x₁]
  have i : 2*x*y≤x+y-2*x*y:=by
    linarith only [sq_nonneg (x-y),mul_nonneg (show 0≤x+y by linarith) (sub_nonneg.mpr s)]
  unfold mix at j
  apply le_of_mul_le_mul_left _ w
  linarith only [j,mul_le_mul_of_nonneg_left k w.le,
    mul_le_mul_of_nonneg_right i (sub_nonneg.mpr o),
    mul_le_mul_of_nonneg_left (min_le_left b c) (mul_pos xo y₁).le,
    mul_le_mul_of_nonneg_left (min_le_right b c) (mul_nonneg h.le x₁)]

theorem gain (h : 0<d) (j : d≤y) (g : y≤x) (s : x+y≤1)
    (t : 1/1000≤a+f-2*min b c) :
    mix a b c f (x+d) (y-d)+d*(x-y+d)/1000≤mix a b c f x y ∨
    mix a b c f (y-d) (x+d)+d*(x-y+d)/1000≤mix a b c f x y := by
  have e : 0≤d*(x-y+d):=mul_nonneg h.le (by linarith)
  have m : 0≤1-(x-y+d):=by linarith
  unfold mix
  rcases le_total b c with r|r
  · left
    rw [min_eq_left r] at t
    linarith only [mul_le_mul_of_nonneg_left t e,
      mul_nonneg (mul_nonneg h.le m) (sub_nonneg.mpr r)]
  · right
    rw [min_eq_right r] at t
    linarith only [mul_le_mul_of_nonneg_left t e,
      mul_nonneg (mul_nonneg h.le m) (sub_nonneg.mpr r),
      mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr r)]

theorem transfer (h : 0<d) (j : d≤y) (g : y≤x) (s : x+y≤1) (l : 0≤z) (r : z≤1/10) :
    Split33.value (rates (x+d) (y-d) z)+d*(x-y+d)/1000≤Split33.value (rates x y z) := by
  obtain ⟨u,w⟩:=winner (rates x y z)
  have cmp:=anchor_compare w (h.trans_le j) g s l r
  rw [expand] at cmp
  let f₀:=(1-z)*(14155/10^5)+z*(7674/10^5)
  have q : 0≤1-z:=by linarith
  have lo : f₀≤bothC u z:=by
    have p : low17≤score u [0,1]:=pair17 (valid_of_mem w.1 1) (valid_of_mem w.1 0)
    unfold f₀ bothC
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [p,low_num17]) q)
      (mul_le_mul_of_nonneg_left (all_open17 w.1) l)
  have k : noneC u z+2*f₀≥589/1000:=by
    unfold noneC f₀
    linarith only [r,mul_le_mul_of_nonneg_left (one_num17 straight_area (valid_of_mem w.1 2)) l]
  have o : f₀≤196/1000:=by unfold f₀;linarith only [l]
  have m:=mul_le_mul_of_nonneg_left lo (mul_nonneg (h.le.trans (j.trans g)) (h.le.trans j))
  have cmp2 : mix (noneC u z) (oneC u z 0) (oneC u z 1) f₀ x y ≤ mix (noneC u z) (196/1000) (196/1000) (196/1000) x y := by apply le_trans _ cmp;exact add_le_add le_rfl m
  have t:=curvature (h.trans_le j) g s cmp2 k o
  have t' : 1/1000≤noneC u z+bothC u z-2*min (oneC u z 0) (oneC u z 1):=t.trans (sub_le_sub (add_le_add le_rfl lo) le_rfl)
  rw [w.value_eq,expand]
  rcases gain h j g s t' with e|e
  · have a:=value_le (rates (x+d) (y-d) z) w.1
    rw [expand] at a
    linarith only [a,e]
  · let σ : Label18:=Equiv.swap 0 1
    have a:=value_le (rates (x+d) (y-d) z ∘ σ) w.1
    rw [value_perm] at a
    have v : cost u (rates (x+d) (y-d) z ∘ σ)=cost u (rates (y-d) (x+d) z) := by
      simp only [cost,Function.comp_apply,show σ 0=1 by decide,show σ 1=0 by decide,
        show σ 2=2 by decide]
      rfl
    rw [v,expand] at a
    linarith only [a,e]

theorem strict_transfer (h : 0<d) (j : d≤y) (g : y≤x) (s : x+y≤1) (l : 0≤z) (r : z≤1/10) :
    Split33.value (rates (x+d) (y-d) z)<Split33.value (rates x y z) := by
  have b : 0<x-y+d:=by linarith
  linarith only [transfer h j g s l r,mul_pos h b]

#print axioms anchor_compare
#print axioms curvature
#print axioms gain
#print axioms transfer
#print axioms strict_transfer
end Transfer37
end
end LimitPath
