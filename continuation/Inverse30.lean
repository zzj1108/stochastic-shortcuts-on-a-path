import Motion30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p q a x y z : ℝ} {u : Output4}

theorem sensitivity30 (hp : Range30 p) (hq : Range30 q) (o : Interior a x y z)
    (g : Cell30 a x y z) : 2/21*|p-q| ≤ dist30 (free30 p (a,x,y,z)) (free30 q (a,x,y,z)) ∧
    dist30 (free30 p (a,x,y,z)) (free30 q (a,x,y,z)) ≤ 3/5*|p-q| := by
  let m:=1-p-q
  have ml : 1/2≤m := by unfold m;linarith [hp.2,hq.2]
  have mu : m≤1 := by unfold m;linarith [hp.1,hq.1]
  have i:=sx_range30 g o ml mu
  obtain ⟨s,t,v⟩:=motion30 o ml mu
  have A : 2*((free30 p (a,x,y,z)).1-(free30 q (a,x,y,z)).1)=
      (-2/5)*(p-q)*sa30 m a y z := by simp only [free30,sa30,ga,m];ring
  have X : (free30 p (a,x,y,z)).2.1-(free30 q (a,x,y,z)).2.1=
      (-4/7)*(p-q)*sx30 m x y z := by simp only [free30,sx30,gx30,mass30,m];ring
  have Y : (free30 p (a,x,y,z)).2.2.1-(free30 q (a,x,y,z)).2.2.1=
      (-2/5)*(p-q)*sy30 a x y z := by simp only [free30,sy30,gy30,gr,d30,m];ring
  have Z : (free30 p (a,x,y,z)).2.2.2-(free30 q (a,x,y,z)).2.2.2=
      (-2/5)*(p-q)*sz30 m a x y z := by simp only [free30,sz30,gz30,m];ring
  have f : 0≤sx30 m x y z := by linarith
  have r:=abs_nonneg (p-q)
  constructor
  · apply le_trans _ (near30.mp (le_refl (dist30 (free30 p (a,x,y,z)) (free30 q (a,x,y,z))))).2.1
    rw [X,abs_mul,abs_mul,abs_of_nonneg f]
    norm_num [abs_div]
    linarith only [mul_le_mul_of_nonneg_left i.1 r]
  rw [near30,A,X,Y,Z]
  simp only [abs_mul,abs_of_nonneg f]
  norm_num [abs_div]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [r,mul_le_mul_of_nonneg_left i.2 r,
    mul_le_mul_of_nonneg_left s r,mul_le_mul_of_nonneg_left t r,mul_le_mul_of_nonneg_left v r]

theorem bilipschitz30 (hp : Range30 p) (hq : Range30 q) :
    1/20*|p-q|≤dist30 (site30 p) (site30 q) ∧ dist30 (site30 p) (site30 q)≤12/5*|p-q| := by
  have s : 2/21*|p-q|≤dist30 (free30 p (site30 q)) (free30 q (site30 q)) ∧
      dist30 (free30 p (site30 q)) (free30 q (site30 q))≤3/5*|p-q| :=
    sensitivity30 hp hq (interior30 hq) (member30 hq)
  rw [fixed30 hq] at s
  have c:=free_lip30 hp (member30 hp) (member30 hq)
  rw [fixed30 hp] at c
  have a:=dist_triangle30 (free30 p (site30 q)) (site30 p) (site30 q)
  rw [dist_comm30 (free30 p (site30 q)) (site30 p)] at a
  have b:=dist_triangle30 (site30 p) (free30 p (site30 q)) (site30 q)
  constructor <;> linarith only [a,b,c,s,abs_nonneg (p-q)]

#print axioms sensitivity30
#print axioms bilipschitz30
end
end LimitPath
