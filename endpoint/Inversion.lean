import FourRows
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}

def K := 28+20*R
def rho := 10*R-14
def W (n : ℕ) := (n:ℝ)^2*probability n
theorem accurate : 14142/10000<R ∧ R<14143/10000 := by
  constructor <;> nlinarith [rsq,rb.1]
theorem scale : 56<K ∧ K<57 ∧ 14/100<rho ∧ rho<15/100 ∧ K*rho=8 := by
  unfold K rho;refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first | linarith [accurate.1,accurate.2] | linear_combination 200*rsq

structure Hit (n h : ℕ) (j : Row) (z w : ℤ) : Prop where
  pos : 0<h
  zpos : 0<z
  wpos : 0≤w
  size : (n:ℤ)=z+w+j.lag
  norm : Pell.norm z w=j.N h

theorem Hit.parity (a : Hit n h j z w) : (n:ℤ)%2=j.parity ∧
    (n:ℤ)%2=(z+j.shift+1)%2 := by
  have i := a.norm
  have v := a.size
  have res (u : ℤ) : u*u%8=0 ∧ u%2=0 ∨ u*u%8=4 ∧ u%2=0 ∨ u*u%8=1 ∧ u%2=1 := by
    have g : u*u%8=u%8*(u%8)%8 := Int.mul_emod .. 
    rw [g]
    have d : u%2=u%8%2 := by omega
    rw [d]
    have k : 0≤u%8 ∧ u%8≤7 := by omega
    obtain ⟨a,b⟩ := k
    interval_cases u%8 <;> decide
  have u := res z; have l := res w
  unfold Pell.norm at i
  cases j <;> simp only [Row.parity,Row.N,Row.lag,Row.shift] at * <;> omega

theorem Hit.offset (a : Hit n h j z w) (small : 100000*h≤n) :
    |(z:ℝ)-(2-R)*((n:ℝ)-j.lag)|≤1/1000 := by
  have hn : 100000*(h:ℝ)≤n := by exact_mod_cast small
  have hh : 1≤(h:ℝ) := by exact_mod_cast a.pos
  have hw : 0≤(w:ℝ) := by exact_mod_cast a.wpos
  have ns : (n:ℝ)=z+w+(j.lag:ℝ) := by exact_mod_cast a.size
  have lag : (j.lag:ℝ)≤2 := by exact_mod_cast (show j.lag≤2 by cases j <;> decide)
  have lo : (n:ℝ)/2≤z+R*w := by nlinarith [rb.1]
  have bd : |(z:ℝ)*z-2*(w*w:ℝ)|≤9*h := by
    have v : |z*z-2*(w*w)|≤9*(h:ℤ) := by
      change |Pell.norm z w|≤_
      rw [a.norm,abs_le]; have := a.pos
      cases j <;> simp only [Row.N] <;> omega
    exact_mod_cast v
  have q : |(z:ℝ)-R*w|≤1/1000 := by
    apply le_of_mul_le_mul_right _ (show 0<(z:ℝ)+R*w by linarith)
    rw [←abs_of_pos (show 0<(z:ℝ)+R*w by linarith),←abs_mul,
      show ((z:ℝ)-R*w)*(z+R*w)=z*z-2*(w*w:ℝ) by linear_combination -((w:ℝ)^2)*rsq,
      abs_of_pos (show 0<(z:ℝ)+R*w by linarith)]
    linarith
  rw [ns,add_sub_cancel_right,
    show (z:ℝ)-(2-R)*(z+w)=(R-1)*(z-R*w) by linear_combination (w:ℝ)*rsq,
    abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_le];constructor <;> linarith [rb.1,rb.2])).trans q

theorem Hit.invert (a : Hit n h j z w) (small : 100000*h≤n) (cut : cutoff≤n) :
    ∃ t : ℝ, ∃ f : Frame n t, Fit f j z w ∧ 1/2≤t := by
  have span := a.offset small
  rw [abs_le] at span
  let k := (z+j.shift).toNat
  have kn : (k:ℤ)=z+j.shift := Int.toNat_of_nonneg (by
    have := a.zpos; have : 0≤j.shift := by cases j <;> decide
    omega)
  have rk : (k:ℝ)=z+(j.shift:ℝ) := by exact_mod_cast kn
  let t := 2*(j.dir:ℝ)*(center n-k)
  have lt : 1/2≤t ∧ t≤2 := by
    unfold t center
    rw [rk]
    cases j <;> norm_num [Row.lag,Row.dir,Row.shift] at span ⊢ <;>
      constructor <;> linarith only [span.1,span.2,rb.1,rb.2]
  have mid : (k:ℝ)=center n-(j.dir:ℝ)*t/2 := by
    unfold t;cases j <;> norm_num [Row.dir]
  have le : k+1≤n := by
    have hn : (100000:ℝ)≤n := by exact_mod_cast (show 100000≤n by have := a.pos;omega)
    have u : (k:ℝ)+1≤n := by
      have rr := mul_le_mul_of_nonneg_right rb.1.le (Nat.cast_nonneg (α:=ℝ) n)
      unfold center at mid
      cases j <;> norm_num [Row.dir] at mid <;> linarith [lt.2,lt.1,rb.2]
    exact_mod_cast u
  have b := a.parity
  have sign : j.dir=1 ∨ j.dir= -1 := by cases j <;> decide
  let g : Frame n t := ⟨(n-k-1)/2,k,j.dir,sign,by omega,mid,⟨by linarith [lt.1],lt.2⟩,cut⟩
  exact ⟨t,g,⟨b.1,rfl,kn,a.size⟩,lt.1⟩

#print axioms Hit.invert
end Ends
