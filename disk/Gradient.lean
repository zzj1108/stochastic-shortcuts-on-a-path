import StarCost
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
open Filter Topology
variable {a x y z p : ℝ}
def gl (a x : ℝ) := 2*a*(1-a)-(x-a)+3*(x-a)^2/4
def gr (a x : ℝ) := -2*x*(1-x)+(x-a)-3*(x-a)^2/4

def ga (p a x y z : ℝ) := gl a x+(1-p)*gl a y+(1-p)^2*gl a z
def gx (p a x y z : ℝ) := gr a x+p*gl x y+p*(1-p)*gl x z
def gy (p a x y z : ℝ) := (1-p)*gr a y+p*gr x y+p*gl y z
def gz (p a x y z : ℝ) := (1-p)^2*gr a z+p*(1-p)*gr x z+p*gr y z

theorem deriv_part {f g : ℝ→ℝ} {b c t : ℝ}
    (h : HasDerivAt f b t) (k : HasDerivAt g c t) :
    HasDerivAt (fun r=>part (f r) (g r)) (gl (f t) (g t)*b+gr (f t) (g t)*c) t := by
  have d:=k.sub h
  have u:=((d.mul (d.const_sub 1)).div_const 2).add ((d.pow 3).div_const 12)
  have e:=u.neg.add ((d.mul (((h.add k).sub_const 1).pow 2)).div_const 2)
  unfold part gain gl gr
  convert e using 1
  norm_num
  ring

theorem stationary_along {f g h k : ℝ→ℝ} {b c d e t : ℝ} (hp : 0<p)
    (o : Interior (f t) (g t) (h t) (k t)) (u : Best (triple (f t) (g t) (h t) (k t)) p)
    (w : HasDerivAt f b t) (r : HasDerivAt g c t) (l : HasDerivAt h d t) (s : HasDerivAt k e t) :
    ga p (f t) (g t) (h t) (k t)*b+gx p (f t) (g t) (h t) (k t)*c+
    gy p (f t) (g t) (h t) (k t)*d+gz p (f t) (g t) (h t) (k t)*e=0 := by
  have a:=w.continuousAt.tendsto
  have x:=r.continuousAt.tendsto
  have y:=l.continuousAt.tendsto
  have z:=s.continuousAt.tendsto
  have m : IsLocalMin (fun i=>orderedCost p (f i) (g i) (h i) (k i)) t := by
    obtain ⟨m1,m2,m3,m4,m5⟩:=o
    filter_upwards [a.eventually_const_lt m1,(x.sub a).eventually_const_lt (sub_pos.mpr m2),
      (y.sub x).eventually_const_lt (sub_pos.mpr m3),(z.sub y).eventually_const_lt (sub_pos.mpr m4),
      z.eventually_lt_const m5] with i i1 i2 i3 i4 i5
    exact star_min hp ⟨m1,m2,m3,m4,m5⟩ u ⟨i1,sub_pos.mp i2,sub_pos.mp i3,sub_pos.mp i4,i5⟩
  have t1:=(deriv_part w r).add ((deriv_part w l).const_mul (1-p))
  have t2:=t1.add ((deriv_part w s).const_mul ((1-p)^2))
  have t3:=t2.add ((deriv_part r l).const_mul p)
  have t4:=t3.add ((deriv_part r s).const_mul (p*(1-p)))
  have g1:=m.hasDerivAt_eq_zero (t4.add ((deriv_part l s).const_mul p))
  unfold ga gx gy gz
  linarith only [g1]

def Critical (p a x y z : ℝ) :=
  ga p a x y z=0 ∧ gx p a x y z=0 ∧ gy p a x y z=0 ∧ gz p a x y z=0
theorem stationary (hp : 0<p) (o : Interior a x y z) (u : Best (triple a x y z) p) :
    Critical p a x y z := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa using stationary_along hp o u (hasDerivAt_id' a) (hasDerivAt_const a x)
      (hasDerivAt_const a y) (hasDerivAt_const a z)
  · simpa using stationary_along hp o u (hasDerivAt_const x a) (hasDerivAt_id' x)
      (hasDerivAt_const x y) (hasDerivAt_const x z)
  · simpa using stationary_along hp o u (hasDerivAt_const y a) (hasDerivAt_const y x)
      (hasDerivAt_id' y) (hasDerivAt_const y z)
  · simpa using stationary_along hp o u (hasDerivAt_const z a) (hasDerivAt_const z x)
      (hasDerivAt_const z y) (hasDerivAt_id' z)
#print axioms stationary
end
end LimitPath
