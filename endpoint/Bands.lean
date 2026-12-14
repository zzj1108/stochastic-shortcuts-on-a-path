import Inversion
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}

def V (j : Row) (h : ℕ) (z w : ℤ) : ℝ := (j.joint8 z w:ℝ)+8*h
def sign (j : Row) : ℝ := if j=Row.D then -1 else 1

private def remainder (j : Row) (m x : ℝ) : ℝ := match j with
  | .A => R*(8*m*x-44*m-16*x+48)-10*m*x+62*m-4*x^2+24*x-68
  | .B => R*(6*m*x+4*m)-10*m*x-6*m-3*x^2-4*x-1
  | .C => R*(6*m*x-2*m)-10*m*x+2*m-3*x^2+2*x+1
  | .D => R*(8*m*x-38*m-16*x+36)-10*m*x+54*m-4*x^2+18*x-52

private theorem rem_eq (a : Hit n h j z w) (x : ℝ)
    (eq : x=z-(2-R)*((n:ℝ)-j.lag)) :
    V j h z w-rho*(n:ℝ)^2=remainder j n x+8*h := by
  have s : (n:ℝ)=z+w+(j.lag:ℝ) := by exact_mod_cast a.size
  have v : (w:ℝ)=(R-1)*(n-j.lag)-x := by linarith
  have u : (z:ℝ)=(2-R)*(n-j.lag)+x := by linarith
  cases j <;> simp only [V,Row.joint8,rho,remainder] <;> push_cast <;>
    rw [u,v] <;> norm_num [Row.lag]
  · linear_combination (-4*(n:ℝ)^2+16*n-16)*rsq
  · linear_combination (-3*(n:ℝ)^2)*rsq
  · linear_combination (-3*(n:ℝ)^2)*rsq
  · linear_combination (-4*(n:ℝ)^2+16*n-16)*rsq

theorem band (a : Hit n h j z w) (small : 100000*h≤n) :
    (n:ℝ)/10 ≤ sign j*(rho*(n:ℝ)^2-V j h z w) ∧
    sign j*(rho*(n:ℝ)^2-V j h z w) ≤ n := by
  obtain ⟨x,hx⟩ : ∃ x : ℝ, x=z-(2-R)*((n:ℝ)-j.lag) := ⟨_,rfl⟩
  have eq := rem_eq a x hx
  have hn : 100000*(h:ℝ)≤n := by exact_mod_cast small
  have hh : 1≤(h:ℝ) := by exact_mod_cast a.pos
  have z0 : 0≤(n:ℝ) := by positivity
  have b : -(1/1000)≤x ∧ x≤1/1000 := by rw [hx];exact abs_le.mp (a.offset small)
  have d := mul_le_mul_of_nonneg_right accurate.1.le z0
  have e := mul_le_mul_of_nonneg_right accurate.2.le z0
  have u := mul_le_mul_of_nonneg_left b.1 z0
  have v := mul_le_mul_of_nonneg_left b.2 z0
  have r : 0≤R := by linarith only [rb.1]
  have q := mul_le_mul_of_nonneg_left b.1 r
  have p := mul_le_mul_of_nonneg_left b.2 r
  have i := mul_le_mul_of_nonneg_left u r
  have l := mul_le_mul_of_nonneg_left v r
  have y := mul_nonneg (sub_nonneg.mpr b.1) (sub_nonneg.mpr b.2)
  have k := sq_nonneg x
  have bx : x^2≤1/1000 := by nlinarith only [y]
  have b₁ : sign .A=1 := rfl
  have b₂ : sign .B=1 := rfl
  have b₃ : sign .C=1 := rfl
  have b₄ : sign .D= -1 := rfl
  cases j <;> simp only [remainder,b₁,b₂,b₃,b₄] at eq ⊢ <;> constructor <;>
    linarith only [eq,hn,hh,b.1,b.2,d,e,u,v,q,p,i,l,bx,k,accurate.1,accurate.2]

theorem v_bounds (a : Hit n h j z w) (small : 100000*h≤n) :
    (n:ℝ)^2/10≤V j h z w ∧ V j h z w≤(n:ℝ)^2/5 := by
  have nn : (100000:ℝ)≤n := by exact_mod_cast (show 100000≤n by have := a.pos;omega)
  have q := mul_le_mul_of_nonneg_right nn (Nat.cast_nonneg n)
  have l := mul_le_mul_of_nonneg_right scale.2.2.1.le (sq_nonneg (n:ℝ))
  have r := mul_le_mul_of_nonneg_right scale.2.2.2.1.le (sq_nonneg (n:ℝ))
  have b := band a small
  unfold sign at b;split at b <;> constructor <;> linarith

theorem broad {n : ℕ} (hz : 0<z) (hw : 0<w) (he : (n:ℤ)=z+w+j.lag) :
    (j.joint8 z w:ℝ)≤20*(n:ℝ)^2 := by
  have d : 0≤j.lag := by cases j <;> decide
  have a : 0≤(z:ℝ) := by exact_mod_cast hz.le
  have b : 0≤(w:ℝ) := by exact_mod_cast hw.le
  have c : (z:ℝ)+w+0≤n := by exact_mod_cast (show z+w+0≤(n:ℤ) by omega)
  have e : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have aux (x y : ℝ) (l : |x|≤4*n) (r : |y|≤4*n) : x*y≤20*(n:ℝ)^2 := by
    have h := mul_le_mul l r (abs_nonneg _) (by positivity)
    rw [←abs_mul] at h
    nlinarith [le_abs_self (x*y)]
  cases j <;> simp only [Row.joint8] <;> push_cast <;> apply aux <;> rw [abs_le] <;> constructor <;> linarith

#print axioms band
end Ends
