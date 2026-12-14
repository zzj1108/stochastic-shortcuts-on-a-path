import FrameBridge
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PathLaw
open Shortcuts
def poly (n k : ℝ) :=
  6*(k-1)*(n-1-k)*(n-1-k)+6*(n-1-k)*k*k+k*k*k+3*k*k+2*k
def residual (w u o : ℝ) :=
  -w+3*R*w^2+w^3-6*(R-2+w)*u^2+3*(R+w)*o
theorem identity (n w u o : ℝ) :
    let k := center n+w
    poly n k-6*(k-1)*u^2-3*(2*n-k-1)*o =
    poly n (center n)-3*R*n*(w^2+D*u^2+o)+residual w u o := by
  unfold poly center D residual
  dsimp only
  linear_combination (3*(n^2*w+2*n*u^2-2*n*w+w))*rsq

def height : ℝ := 2*(rad:ℝ)+10
def errS (h : ℝ) := h+3*2*h^2+h^3+6*(2+2+h)*h^2+3*(2+h)*1
def capS (h : ℝ) := h^2+2*h^2+1
theorem bounds {w u o h : ℝ} (hw : |w|≤h) (hu : |u|≤h) (ho : |o|≤1) :
    |residual w u o|≤errS h ∧ |w^2+D*u^2+o|≤capS h := by
  have rr : |R|≤2 := abs_le.mpr ⟨by linarith [rb.1],by linarith [rb.2]⟩
  have dd : |D|≤2 := by unfold D;rw [abs_le];constructor <;> linarith [rb.1,rb.2]
  have hn := (abs_nonneg _).trans hw
  have r₁ : |R-2+w|≤2+2+h :=
    (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add rr (by norm_num))) hw)
  have r₂ : |R+w|≤2+h := (abs_add_le ..).trans (add_le_add rr hw)
  constructor
  · unfold residual errS
    refine (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
    all_goals simp only [abs_mul,abs_pow,abs_neg]; gcongr <;> norm_num
  · unfold capS
    refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ho)
    all_goals simp only [abs_mul,abs_pow]; gcongr

namespace Frame
variable {n : ℕ} {t : ℝ} (f : Frame n t)
def cost (e : Chord n) := solo ((n:ℤ)%2) (f.idx e) (imbalance e) (t/2)

theorem exact_gain (e : Chord n) (he : legalSingle e) :
    let k : ℝ := span e
    let u : ℝ := imbalance e
    let o : ℝ := if f.idx e%2=(n:ℤ)%2 then 1 else 0
    24*(chordGain e:ℝ)=poly n k-6*(k-1)*u^2-3*(2*n-k-1)*o := by
  have a := gain_remainder e.1 e.2 he
  change 24*(chordGain e:ℤ)+6*((span e:ℤ)-1)*imbalance e*imbalance e-pot n (span e) =
    2*(span e:ℤ)-(if span e%2=0 then 0 else 3*(2*(n:ℤ)-span e-1)) at a
  have hp := (f.basic e he).2.1
  unfold pot at a
  dsimp only at a ⊢
  unfold poly
  by_cases h : span e%2=0
  · rw [if_pos h] at a;rw [if_neg (mt hp.mpr (not_not.mpr h))]
    have b := congrArg (fun x : ℤ => (x:ℝ)) a
    push_cast at b;linarith only [b]
  · rw [if_neg h] at a;rw [if_pos (hp.mp h)]
    have b := congrArg (fun x : ℤ => (x:ℝ)) a
    push_cast at b;linarith only [b]

theorem gain_bound (e : Chord n) (he : legalSingle e) (a : f.Near e) :
    |24*(chordGain e:ℝ)-(poly n (center n)-3*R*n*f.cost e)|≤errS height ∧
    |f.cost e|≤capS height := by
  let w : ℝ := (span e:ℝ)-center n
  let u : ℝ := imbalance e
  let o : ℝ := if f.idx e%2=(n:ℤ)%2 then 1 else 0
  have h : |(span e:ℝ)-f.k|≤2*(rad:ℝ)+2 ∧ |u|≤2*(rad:ℝ)+2 := by
    have x := f.form;have y := e.2.isLt
    unfold Near close m at a;unfold legalSingle at he
    have g : |(span e:ℤ)-f.k|≤2*(rad:ℤ)+2 ∧ |imbalance e|≤2*(rad:ℤ)+2 := by
      unfold span imbalance tailR;simp only [abs_le];omega
    unfold u;exact_mod_cast g
  have b := f.middle
  have z := f.limits
  have d : |w|≤height := by
    simp only [abs_le] at h
    unfold w height;rw [abs_le]
    rcases f.sign with s|s <;> rw [s] at b <;> push_cast at b <;> constructor <;> linarith
  have du : |u|≤height := by unfold height;linarith [h.2]
  have do' : |o|≤1 := by unfold o;split <;> norm_num
  have q : w^2+D*u^2+o=f.cost e := by
    have g : (span e:ℝ)=f.k+(f.s:ℝ)*f.idx e := by exact_mod_cast (f.basic e he).2.2
    rw [b] at g
    unfold w cost solo
    rw [g]
    unfold u o
    rcases f.sign with s|s <;> rw [s] <;> push_cast <;> ring
  have c := bounds d du do'
  have eq := identity n w u o
  dsimp only at eq
  rw [show center n+w=(span e:ℝ) by unfold w;ring,q] at eq
  rw [←q] -- rewrite the cost for the second bound
  refine ⟨?_,c.2⟩
  rw [q,f.exact_gain e he]
  change |poly n (span e)-6*((span e:ℝ)-1)*u^2-3*(2*n-span e-1)*o - _|≤_
  rw [eq,add_sub_cancel_left]
  exact c.1

def anchor (n : ℕ) (t : ℝ) := 4*poly n (center n)-3*R*n*t^2
def ucap := 4*capS height+4

theorem profile_bound (e d : Chord n) (v : valid e d=true) (he : f.Near e) (hd : f.Near d) :
    let T := U ((n:ℤ)%2) (f.tag e d) t
    |48*((profile e d).solo:ℝ) - (anchor n t-3*R*n*T)|≤4*errS height ∧ |T|≤ucap := by
  obtain ⟨a,b,_⟩ := (valid_iff ..).mp v
  obtain ⟨ae,be⟩ := f.gain_bound e a he
  obtain ⟨ad,bd⟩ := f.gain_bound d b hd
  have k : U ((n:ℤ)%2) (f.tag e d) t=2*(f.cost e+f.cost d)-t^2 := by
    have g := key_cost (p:=(n:ℤ)%2) (by omega) (f.idx e) (imbalance e) (f.idx d) (imbalance d) (t/2)
    rw [show 2*(t/2)=t by ring] at g
    unfold tag cost;rw [g];ring
  have tt : t^2≤4 := by nlinarith [f.limits.1,f.limits.2]
  dsimp only
  rw [k,singles,Nat.cast_add]
  unfold anchor ucap
  simp only [abs_le] at ae ad be bd ⊢
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [sq_nonneg t]
end Frame
end PathLaw
