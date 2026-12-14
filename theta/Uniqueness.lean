import NoReturn
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b x y z l m n p : ℝ}

def sector (a x y z : ℝ) := 1/5≤a ∧ a≤1/4 ∧ 3/4≤x ∧ x≤y ∧ y≤z ∧ z≤4/5

theorem in_sector (hp : Tiny p) (h : Canonical p a x y z) : sector a x y z := by
  obtain ⟨_,s,t⟩:=strict_gaps hp h.left h.short h.middle h.long
  have u : 201/1000≤A := by
    unfold A τ
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  have d:=abs_le.mp h.left
  exact ⟨by linarith [hp.width_le,hp.2],by linarith [basic,hp.width_le,hp.2],
    s.le,h.inside.2.2.1.le,h.inside.2.2.2.1.le,t.le⟩

def pairing (a x b l : ℝ) := (gl a x-gl b l)*(a-b)+(gr a x-gr b l)*(x-l)

theorem pair_id (a x b l : ℝ) : pairing a x b l=
    2*(1-a-b)*(a-b)^2+2*(x+l-1)*(x-l)^2+
    (1-3*((x-a)+(l-b))/4)*((x-l)-(a-b))^2 := by
  unfold pairing gl gr;ring

theorem long_pair (a1 : 1/5≤a) (a2 : a≤1/4) (x1 : 3/4≤x) (x2 : x≤4/5)
    (b1 : 1/5≤b) (b2 : b≤1/4) (l1 : 3/4≤l) (l2 : l≤4/5) :
    (a-b)^2+(x-l)^2 ≤ pairing a x b l := by
  rw [pair_id]
  have h : 1≤2*(1-a-b):=by linarith
  have g : 1≤2*(x+l-1):=by linarith
  have t : 0≤1-3*((x-a)+(l-b))/4:=by linarith
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (a-b)),
    mul_le_mul_of_nonneg_right g (sq_nonneg (x-l)),mul_nonneg t (sq_nonneg ((x-l)-(a-b)))]

theorem short_pair (a1 : 3/4≤a) (a2 : a≤4/5) (x1 : 3/4≤x) (x2 : x≤4/5)
    (b1 : 3/4≤b) (b2 : b≤4/5) (l1 : 3/4≤l) (l2 : l≤4/5) :
    -2*(a-b)^2 ≤ pairing a x b l := by
  rw [pair_id]
  have h : -2≤2*(1-a-b):=by linarith
  have g : 0≤2*(x+l-1):=by linarith
  have t : 0≤1-3*((x-a)+(l-b))/4:=by linarith
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (a-b)),
    mul_nonneg g (sq_nonneg (x-l)),mul_nonneg t (sq_nonneg ((x-l)-(a-b)))]

theorem balance (h : Critical p a x y z) (k : Critical p b l m n) :
    pairing a x b l+(1-p)*pairing a y b m+(1-p)^2*pairing a z b n+
    p*pairing x y l m+p*(1-p)*pairing x z l n+p*pairing y z m n=0 := by
  have t : (ga p a x y z-ga p b l m n)*(a-b)+(gx p a x y z-gx p b l m n)*(x-l)+
      (gy p a x y z-gy p b l m n)*(y-m)+(gz p a x y z-gz p b l m n)*(z-n)=0 := by
    rw [h.1,h.2.1,h.2.2.1,h.2.2.2,k.1,k.2.1,k.2.2.1,k.2.2.2];ring
  unfold ga gx gy gz at t
  unfold pairing
  linarith only [t]

theorem unique_critical (hp : SmallP p) (s : sector a x y z) (t : sector b l m n)
    (h : Critical p a x y z) (k : Critical p b l m n) : a=b ∧ x=l ∧ y=m ∧ z=n := by
  obtain ⟨a1,a2,x1,xy,yz,z2⟩:=s
  obtain ⟨b1,b2,l1,lm,mn,n2⟩:=t
  have y1:=x1.trans xy
  have z1:=y1.trans yz
  have y2:=yz.trans z2
  have x2:=xy.trans y2
  have m1:=l1.trans lm
  have n1:=m1.trans mn
  have m2':=mn.trans n2
  have l2:=lm.trans m2'
  have q : 1/2≤1-p:=by linarith [hp.2]
  have j : 1/2≤(1-p)^2:=by nlinarith [hp.2,sq_nonneg p]
  have p0:=hp.1
  have p1:=hp.2
  have q0 : 0≤1-p:=by linarith
  have r : 0≤p*(1-p):=by positivity
  have low {u v c : ℝ} (g : u^2+v^2≤c) {s : ℝ} (f : 1/2≤s) : (u^2+v^2)/2≤s*c := by
    have nn:0≤c:=by linarith only [g,sq_nonneg u,sq_nonneg v]
    linarith only [g,mul_le_mul_of_nonneg_right f nn]
  have neg {u c s : ℝ} (g : -2*u^2≤c) (d : 0≤s) (e : s≤1/1000) : -u^2/500≤s*c := by
    linarith only [mul_le_mul_of_nonneg_left g d,mul_le_mul_of_nonneg_right e (sq_nonneg u)]
  have eq : (a-b)^2+(x-l)^2+(y-m)^2+(z-n)^2≤0 := by
    linarith only [balance h k,long_pair a1 a2 x1 x2 b1 b2 l1 l2,
      low (long_pair a1 a2 y1 y2 b1 b2 m1 m2') q,low (long_pair a1 a2 z1 z2 b1 b2 n1 n2) j,
      neg (short_pair x1 x2 y1 y2 l1 l2 m1 m2') p0.le p1,
      neg (short_pair x1 x2 z1 z2 l1 l2 n1 n2) r (by nlinarith [sq_nonneg p]),
      neg (short_pair y1 y2 z1 z2 m1 m2' n1 n2) p0.le p1,
      sq_nonneg (a-b),sq_nonneg (x-l),sq_nonneg (y-m),sq_nonneg (z-n)]
  refine ⟨?_,?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;>
    apply le_antisymm _ (sq_nonneg _) <;>
    linarith only [eq,sq_nonneg (a-b),sq_nonneg (x-l),sq_nonneg (y-m),sq_nonneg (z-n)]

theorem canonical_unique (hp : Tiny p) (h : Canonical p a x y z) (k : Canonical p b l m n) :
    a=b ∧ x=l ∧ y=m ∧ z=n :=
  unique_critical hp.small (in_sector hp h) (in_sector hp k)
    (stationary hp.1 h.inside h.best) (stationary hp.1 k.inside k.best)
#print axioms unique_critical
#print axioms canonical_unique
end
end LimitPath
