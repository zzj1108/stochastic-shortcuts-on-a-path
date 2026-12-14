import FrameBridge
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace PathLaw
open Shortcuts
def vol (l m r a b c d : ℕ) :=
  (2*l*r+m*(m+1))*delta (b-a) (d-c) +
  2*(l+r)*m*delta (b+a) (d+c) +
  4*l*m*micro a c (delta b d) + 4*m*r*micro b d (delta a c)

def volError : ℝ := 2000*(4*(rad:ℝ)+4)

theorem mul_approx {u v a b N : ℝ} (p : 0≤a) (q : a≤1)
    (x : 0≤N) (y : 0≤v) (z : v≤N)
    (ha : |u-a*N|≤4) (hb : |v-b*N|≤4) :
    |u*v-a*b*N^2|≤8*N := by
  rw [show u*v-a*b*N^2=(u-a*N)*v+a*N*(v-b*N) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg y,abs_of_nonneg (mul_nonneg p x)]
  have h : a*N≤N := mul_le_of_le_one_left x q
  linarith only [mul_le_mul ha z y (by norm_num),mul_le_mul h hb (abs_nonneg _) x]

theorem micro_sum {a b c d : ℕ} (x : a≤b) (y : c≤d) :
    ((micro a c (delta b d):ℕ):ℤ)+micro b d (delta a c) =
    max 0 (min (delta (b-a) (d-c):ℤ) (delta (b+a) (d+c):ℤ)-2) := by
  unfold micro delta
  by_cases h : a≤c <;> by_cases g : b≤d <;> omega

def coeff := 3-2*R
def Vcap : ℝ := 4*(rad:ℝ)+4
theorem combineVol (l m r a b c d N : ℝ) (p : 0≤N) (ml : 0≤m) (mh : m≤N)
    (q₁ : |l-((R-1)/2)*N|≤4) (q₂ : |m-((2-R)/2)*N|≤4) (q₃ : |r-((R-1)/2)*N|≤4)
    (ha : |a|≤Vcap) (hb : |b|≤Vcap) (hc : |c|≤Vcap) (hd : |d|≤Vcap)
    (rl : 0≤r) (rh : r≤N) :
    |(2*l*r+m*(m+1))*a+2*(l+r)*m*b+4*l*m*c+4*m*r*d
      - coeff*N^2*(a+R*(b+(c+d)))|≤volError*N := by
  let u := (R-1)/2
  let v := (2-R)/2
  have pu : 0≤u := by unfold u;linarith [rb.1]
  have qu : u≤1 := by unfold u;linarith [rb.2]
  have pv : 0≤v := by unfold v;linarith [rb.2]
  have qv : v≤1 := by unfold v;linarith [rb.1]
  have ll := mul_approx (b:=u) pu qu p rl rh q₁ q₃
  have lm := mul_approx (b:=v) pu qu p ml mh q₁ q₂
  have mm := mul_approx (b:=v) pv qv p ml mh q₂ q₂
  have mr := mul_approx (b:=u) pv qv p rl rh q₂ q₃
  have e : coeff=2*u*u+v*v := by unfold coeff u v;linear_combination (-3/4)*rsq
  have g : coeff*R=4*u*v := by unfold coeff u v;linear_combination -rsq
  have z1 : |2*l*r+m*(m+1)-coeff*N^2|≤40*N := by
    rw [e];simp only [abs_le] at ll mm ⊢;constructor <;> linarith
  have z2 : |2*(l+r)*m-coeff*R*N^2|≤40*N := by
    rw [g];simp only [abs_le] at lm mr ⊢;constructor <;> linarith
  have z3 : |4*l*m-coeff*R*N^2|≤40*N := by
    rw [g];simp only [abs_le] at lm ⊢;constructor <;> linarith
  have z4 : |4*m*r-coeff*R*N^2|≤40*N := by
    rw [g];simp only [abs_le] at mr ⊢;constructor <;> linarith
  have aux (x y : ℝ) (hx : |x|≤40*N) (hy : |y|≤Vcap) :
      -(40*N*Vcap)≤x*y ∧ x*y≤40*N*Vcap := by
    rw [←abs_le,abs_mul];exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  have a1 := aux _ _ z1 ha;have a2 := aux _ _ z2 hb
  have a3 := aux _ _ z3 hc;have a4 := aux _ _ z4 hd
  have h : 0≤Vcap*N := by unfold Vcap;positivity
  change |_ - _|≤2000*Vcap*N
  rw [abs_le];constructor <;> linarith only [h,a1.1,a1.2,a2.1,a2.2,a3.1,a3.2,a4.1,a4.2]
namespace Frame
variable {n : ℕ} {t : ℝ} (f : Frame n t)
theorem weight (e d : Chord n) (he : legalSingle e) (hd : legalSingle d) :
    G (f.tag e d) =
    (delta (e.2.val-e.1.val) (d.2.val-d.1.val):ℝ)+
    R*((delta (e.2.val+e.1.val) (d.2.val+d.1.val):ℝ)+
    ((micro e.1.val d.1.val (delta e.2.val d.2.val):ℝ)+micro e.2.val d.2.val (delta e.1.val d.1.val))) := by
  have le := e.2.isLt;have ld := d.2.isLt;unfold legalSingle at he hd
  have a : (f.tag e d).a=(delta (e.2.val-e.1.val) (d.2.val-d.1.val):ℤ) := by
    dsimp [tag,key,idx,span,delta];rw [abs_eq_max_neg]
    rcases f.sign with s|s <;> simp only [s,neg_mul,one_mul] <;> omega
  have b : (f.tag e d).b=(delta (e.2.val+e.1.val) (d.2.val+d.1.val):ℤ) := by
    dsimp [tag,key,imbalance,tailR,delta];rw [abs_eq_max_neg];omega
  have m := congrArg (fun x : ℤ => (x:ℝ)) (micro_sum (by omega : e.1.val≤e.2.val)
    (by omega : d.1.val≤d.2.val))
  push_cast at m
  unfold G;rw [a,b];push_cast;rw [m]

theorem volume_bound (e d : Chord n) (he : legalSingle e) (hd : legalSingle d)
    (a : f.Near e) (b : f.Near d) :
    |(vol f.l f.m f.right e.1.val e.2.val d.1.val d.2.val:ℝ) -
       coeff*(n:ℝ)^2*G (f.tag e d)|≤volError*n := by
  rw [f.weight e d he hd]
  unfold vol;push_cast
  have h := f.shape
  have y : f.m≤n := by omega
  have z : f.right≤n := by omega
  unfold Near close at a b
  have cap (x : ℕ) (q : x≤4*rad+4) : |(x:ℝ)|≤Vcap := by
    rw [abs_of_nonneg (by positivity)];unfold Vcap;exact_mod_cast q
  obtain ⟨al,am,ar⟩ := f.approx
  apply combineVol _ _ _ _ _ _ _ _ (by positivity) (by positivity) (by exact_mod_cast y)
    al am ar _ _ _ _ (by positivity) (by exact_mod_cast z)
  all_goals apply cap; dsimp [micro,delta]; omega
end Frame
end PathLaw
