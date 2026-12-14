import SoloBridge
import CompareBridge
import VolumeBridge
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace PathLaw
open Shortcuts Shortcuts.Spectrum Frame

def bill : ℝ := 2*(12*(rad:ℝ)*(7*(2*(4*rad+4)+1)))
def Cjoint := volError+bill
def error := 4*errS height+12*upperConstant*Cjoint+3*upperConstant*ucap+1

theorem nonneg_constants : 0≤errS height ∧ 0≤Cjoint ∧ 0≤ucap ∧ 0<error := by
  unfold error
  have a : 0≤errS height := by unfold errS height;positivity
  have b : 0≤Cjoint := by unfold Cjoint volError bill;positivity
  have c : 0≤ucap := by unfold ucap capS height;positivity
  exact ⟨a,b,c,by positivity⟩

def actual (n : ℕ) (t : ℝ) (a : Profile) (p : ℝ) :=
  ((1-p/2)*anchor n t-48*line a p)/(3*R*n)

theorem scales {n : ℕ} (hn : 0<n) {s : Profile} {t : ℝ} {z : Key} {p : ℝ}
    (hp : 0≤p) (hp' : p≤1) (cap : n*p≤(upperConstant:ℝ))
    (soloEst : |48*(s.solo:ℝ) - (anchor n t-3*R*n*U ((n:ℤ)%2) z t)|≤4*errS height)
    (ub : |U ((n:ℤ)%2) z t|≤ucap)
    (jointEst : |4*(s.joint:ℝ)-2*s.solo-coeff*(n:ℝ)^2*G z|≤Cjoint*n) :
    |actual n t s p-proxy ((n:ℤ)%2) z t (n*p)|≤error/n := by
  let u := U ((n:ℤ)%2) z t
  let E := 48*(s.solo:ℝ) - (anchor n t-3*R*n*u)
  let J := 4*(s.joint:ℝ)-2*s.solo-coeff*(n:ℝ)^2*G z
  have hR : 1≤R ∧ R≤2 := by constructor <;> linarith [rb.1,rb.2]
  have id : 3*R*lam=12*coeff := by unfold lam coeff;linear_combination 18*rsq
  have r : 0<R := by linarith [rb.1]
  have N : 0<(n:ℝ) := by positivity
  have den : 0<3*R*n := by positivity
  have eq : actual n t s p-proxy ((n:ℤ)%2) z t (n*p)=
      (-((1-p/2)*E)-12*p*J-3*R*(n*p)*u/2)/(3*R*n) := by
    unfold actual proxy
    rw [sub_eq_iff_eq_add,div_eq_iff den.ne',add_mul,div_mul_cancel₀ _ den.ne']

    unfold J E u line
    linear_combination (n:ℝ)^2*p*G z*id
  have en := nonneg_constants
  have e : |(1-p/2)*E|≤4*errS height := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0≤1-p/2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans soloEst
  have j : |12*p*J|≤12*upperConstant*Cjoint := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤12*p)]
    linarith only [mul_le_mul_of_nonneg_left jointEst (show 0≤12*p by positivity),
      mul_le_mul_of_nonneg_right cap en.2.1]
  have v : |3*R*(n*p)*u/2|≤3*upperConstant*ucap := by
    rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤3*R*(n*p)),abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have q := mul_le_mul hR.2 cap (by positivity) (by norm_num)
    have y := mul_le_mul (show 3*R*(n*p)≤6*(upperConstant:ℝ) by linarith only [q])
      ub (abs_nonneg _) (by positivity)
    unfold u;linarith only [y]
  rw [eq,abs_div,abs_of_pos den,div_le_div_iff₀ den N]
  have pre : |-((1-p/2)*E)-12*p*J-3*R*(n*p)*u/2|≤error := by
    apply (abs_sub ..).trans
    apply le_trans (add_le_add ((abs_sub ..).trans (add_le_add ((abs_neg _).le.trans e) j)) v)
    unfold error;linarith
  linarith only [mul_le_mul_of_nonneg_right pre N.le,
    mul_le_mul_of_nonneg_right hR.1 (show 0≤error*n from mul_nonneg en.2.2.2.le N.le),
    mul_pos en.2.2.2 N]
end PathLaw
