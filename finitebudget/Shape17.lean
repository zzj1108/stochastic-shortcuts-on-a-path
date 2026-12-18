import States
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
def alpha17 : ℝ := (9-2*Real.sqrt 14)/5
def base17 (L : ℝ) : ℝ := (-5*L^3+27*L^2-15*L+9)/48
def low17 := base17 alpha17

theorem root17 : 5*alpha17^2-18*alpha17+5=0 ∧
    303337/10^6 < alpha17 ∧ alpha17<303338/10^6 := by
  have a:=Real.sq_sqrt (by norm_num : (0:ℝ)≤14)
  have b:=Real.sqrt_nonneg 14
  unfold alpha17
  refine ⟨by linarith, ?_, ?_⟩ <;> nlinarith

theorem low_num17 : 14155/100000 < low17 := by
  obtain ⟨e,l,r⟩:=root17
  unfold low17 base17
  linarith only [e,l,r,congrArg (fun x : ℝ=>x*alpha17) e]

theorem curve17 {L : ℝ} (h : L≤1) :
    low17+(L-alpha17)^2/3 ≤ base17 L := by
  obtain ⟨e,_,r⟩:=root17
  have id : base17 L-low17=(L-alpha17)^2*(27-5*L-10*alpha17)/48 := by
    unfold low17 base17
    linarith only [congrArg (fun x : ℝ=>x*(L-alpha17)) e]
  have f:=mul_nonneg (sq_nonneg (L-alpha17))
    (show 0≤11-5*L-10*alpha17 by linarith)
  linarith only [f,id]

def tails17 (a : ℝ) := a^2-2*a^3/3
def gap17 (a : ℝ) := a^2/2-a^3/4

theorem single17 (straight_area : area base=1/3) {a b : ℝ} (v : valid (a,b)) :
    single (a,b)=tails17 a+gap17 (b-a)+tails17 (1-b) := by
  rw [single_formula v.1 v.2.1 v.2.2,straight_area]
  unfold tails17 gap17 gain
  ring

theorem one_num17 (straight_area : area base=1/3) {e : Edge} (v : valid e) : 19526/10^5 ≤ single e := by
  apply le_trans _ (anchor_min v)
  have l:=tau_eq
  have r : τ≤585787/10^6:=by
    unfold τ
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  have w : 585786/10^6≤τ:=by
    unfold τ
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  change 19526/10^5 ≤ single ((1-τ)/2,(1+τ)/2)
  rw [single17 straight_area anchor_valid]
  unfold tails17 gap17
  linarith only [w,r,l,congrArg (fun x : ℝ=>x*τ) l]

theorem three17 {a b c : ℝ} (l : 0≤a) (r : c≤1) (h : a≤c) :
    low17≤tails17 a+gap17 (b-a)+gap17 (c-b)+tails17 (1-c) := by
  let L:=a+1-c
  let i:=(a+c-1)/2
  let j:=(2*b-a-c)/2
  have f:=curve17 (show L≤1 by unfold L;linarith)
  have g : tails17 a+gap17 (b-a)+gap17 (c-b)+tails17 (1-c)=
      base17 L+2*(1-L)*i^2+(1+3*L)*j^2/4:=by
    unfold tails17 gap17 base17 L i j
    ring
  rw [g]
  have u : 0≤L:=by unfold L;linarith
  have v : 0≤1-L:=by unfold L;linarith
  exact (le_trans (le_add_of_nonneg_right (by positivity)) f).trans
    ((le_add_of_nonneg_right (show 0≤2*(1-L)*i^2 by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))

#print axioms curve17
#print axioms one_num17
end
end LimitPath
