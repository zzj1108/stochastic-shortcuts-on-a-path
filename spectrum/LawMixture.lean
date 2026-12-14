import LawTransfer
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Filter Topology Finset
noncomputable section
namespace PathLaw

def piece : List Branch → ℝ → ℝ
  | [], _ => 0
  | r::rs, t => if t < H r then F r t else piece rs t

private theorem starts {rs : List Branch} {a b : ℝ} (hp : Partition rs a b)
    {r : Branch} (h : r∈rs) : a≤L r := by
  induction hp with
  | nil => simp at h
  | @cons a b s rest q w hrest ih =>
    rcases List.mem_cons.mp h with e|e
    · subst r;exact q.ge
    · exact q ▸ w.le.trans (ih e)

theorem piece_correct {rs : List Branch} {a b : ℝ} (hp : Partition rs a b)
    {r : Branch} (h : r∈rs) {t : ℝ} (l : L r≤t) (g : t<H r) : piece rs t=F r t := by
  induction hp with
  | nil => simp at h
  | @cons a b s rest q w hrest ih =>
    rw [piece]
    rcases List.mem_cons.mp h with e|e
    · subst r;rw [if_pos g]
    · rw [if_neg (not_lt.mpr ((starts hrest e).trans l))]
      exact ih e

def shift (odd : Bool) := if odd then (-1:ℝ)/2 else -R/2
def prediction (odd : Bool) (i : ℕ) := piece (rows odd) (phase (shift odd) i)
def atom := 2+2*R
def sizeMass := (5-3*R)/2
def cdf (y : ℝ) := (branchMass evenRows 1 y 0 + branchMass oddRows 1 y 0)/2

theorem prediction_tracks (odd : Bool) : Tracks (rows odd) (shift odd) (prediction odd) := by
  intro e he
  refine Eventually.of_forall fun i r hr h g => ?_
  rw [prediction,piece_correct (spans odd) hr (by linarith : L r ≤ phase (shift odd) i)
    (by linarith),sub_self,abs_zero]
  exact he

private theorem even_regular (y : ℝ) : admissible evenRows y := by
  intro r hr
  simp only [evenRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  left
  rcases hr with rfl|rfl|rfl|rfl <;> norm_num [gradient,readQ,e0,e1,e2,e3] <;>
    linarith [rb.1,rb.2]
private theorem odd_regular {y : ℝ} (h : y≠atom) : admissible oddRows y := by
  intro r hr
  simp only [oddRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · right;simpa [offset,o0,readQ,atom] using h
  · left;norm_num [gradient,readQ,o1];linarith [rb.1]
  · right;simpa [offset,o2,readQ,atom] using h

/-- Empirical frequencies on the 2N vertex counts 0 through 2N−1. -/
def paired (X Y : ℕ → ℝ) (y : ℝ) (n : ℕ) := (frequency X y n+frequency Y y n)/2

theorem mixture {X Y : ℕ→ℝ} (hx : Tracks evenRows (shift false) X)
    (hy : Tracks oddRows (shift true) Y) {y : ℝ} (reg : y≠atom) :
    Tendsto (paired X Y y) atTop (𝓝 (cdf y)) := by
  exact ((tracked_cdf (spans false) hx (even_regular y)).add
    (tracked_cdf (spans true) hy (odd_regular reg))).div_const 2

theorem model_distribution {y : ℝ} (h : y≠atom) :
    Tendsto (paired (prediction false) (prediction true) y) atTop (𝓝 (cdf y)) :=
  mixture (prediction_tracks false) (prediction_tracks true) h

def background (y : ℝ) := (branchMass evenRows 1 y 0 + mass o1 1 y 0)/2

theorem mass_slope {r : Branch} (h : gradient r≠0) :
    Continuous (fun y => mass r 1 y 0) := by
  unfold mass cut
  simp only [one_mul]
  rcases lt_or_gt_of_ne h with d|d
  · simp only [if_neg (not_lt.mpr d.le),if_pos d]
    fun_prop
  · simp only [if_pos d]
    fun_prop

theorem background_continuous : Continuous background := by
  have a := mass_slope (r:=e0) (by norm_num [gradient,e0,readQ];linarith [rb.1])
  have b := mass_slope (r:=e1) (by norm_num [gradient,e1,readQ];linarith [rb.1])
  have c := mass_slope (r:=e2) (by norm_num [gradient,e2,readQ];linarith [rb.1])
  have d := mass_slope (r:=e3) (by norm_num [gradient,e3,readQ];linarith [rb.1])
  have e := mass_slope (r:=o1) (by norm_num [gradient,o1,readQ];linarith [rb.1])
  exact (((a.add (b.add (c.add (d.add continuous_const)))).add e).div_const 2)

theorem jump_identity (y : ℝ) :
    cdf y = background y + if atom<y then sizeMass else 0 := by
  have a : gradient o0=0 := by simp [gradient,readQ,o0]
  have b : gradient o2=0 := by simp [gradient,readQ,o2]
  have c : offset o0=atom := by simp [offset,readQ,o0,atom]
  have d : offset o2=atom := by simp [offset,readQ,o2,atom]
  have m (r : Branch) (h : gradient r=0) (g : offset r=atom) (w : L r≤H r) :
      mass r 1 y 0 = if atom<y then (H r-L r)/2 else 0 := by
    simp [mass,cut,h,g,sub_pos,max_eq_right (sub_nonneg.mpr w),ite_div]
  have e := m o0 a c (by norm_num [L,H,o0,readQ];linarith [rb.2])
  have f := m o2 b d (by norm_num [L,H,o2,readQ];linarith [rb.2])
  unfold cdf background
  change (branchMass evenRows 1 y 0+(mass o0 1 y 0+(mass o1 1 y 0+(mass o2 1 y 0+0))))/2=_
  rw [e,f]
  split
  · norm_num [L,H,o0,o2,readQ,sizeMass];ring
  · ring

theorem jump_size :
    Tendsto cdf (𝓝[≤] atom) (𝓝 (background atom)) ∧
    Tendsto cdf (𝓝[>] atom) (𝓝 (background atom+sizeMass)) ∧
    37867/100000<sizeMass ∧ sizeMass<37869/100000 := by
  have c := background_continuous.continuousAt (x:=atom)
  refine ⟨?_,?_,?_,?_⟩
  · apply (c.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [jump_identity,if_neg (not_lt.mpr (Set.mem_Iic.mp hy)),add_zero]
  · apply ((c.tendsto.mono_left nhdsWithin_le_nhds).add_const sizeMass).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [jump_identity,if_pos (Set.mem_Ioi.mp hy)]
  · unfold sizeMass
    nlinarith [rsq,rb.1]
  · unfold sizeMass
    nlinarith [rsq,rb.1]

#print axioms model_distribution
#print axioms jump_size
end PathLaw
