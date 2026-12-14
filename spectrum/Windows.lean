import Folded
import LawCut
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Finset Filter Topology
namespace PathLaw
def lower (r : Branch) (dir y e : ℝ) :=
  low (L r+e) (H r-e) (dir*gradient r) (dir*(y-offset r)-e)
def upper (r : Branch) (dir y e : ℝ) :=
  high (L r+e) (H r-e) (dir*gradient r) (dir*(y-offset r)-e)
def inside (r : Branch) (dir y e t : ℝ) : Prop :=
  lower r dir y e≤t ∧ t<upper r dir y e
instance (r : Branch) (dir y e t : ℝ) : Decidable (inside r dir y e t) := by
  unfold inside;infer_instance

theorem belongs {r : Branch} {dir y e t : ℝ} (h : inside r dir y e t) :
    L r+e ≤ t ∧ t < H r-e ∧ dir*F r t ≤ dir*y-e := by
  have z := cut_inside h.1 h.2
  rw [F_linear]
  refine ⟨z.1,z.2.1,?_⟩
  linarith only [z.2.2]

theorem trimmed_limit {r : Branch} {e : ℝ} (hl : 0≤L r) (hh : H r≤2)
    (he : 0≤e) (dir y u : ℝ) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, ind (inside r dir y e (phase u i))) / n)
      atTop (𝓝 (mass r dir y e)) := by
  have eq : mass r dir y e = max 0 (upper r dir y e-lower r dir y e)/2 := by
    rw [mass,cut_eq];rfl
  rw [eq]
  by_cases h : lower r dir y e<upper r dir y e
  · have a := belongs (r:=r) (dir:=dir) (y:=y) (e:=e) (t:=lower r dir y e) ⟨le_rfl,h⟩
    have b : upper r dir y e≤H r-e := by
      by_contra! g
      have l : inside r dir y e (H r-e) := ⟨a.2.1.le,g⟩
      exact (lt_irrefl _) (belongs l).2.1
    rw [max_eq_right (sub_nonneg.mpr h.le)]
    exact phase_uniform u _ _ (by linarith [a.1]) h.le (b.trans (by linarith))
  · rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
    have eq0 (i : ℕ) : ind (inside r dir y e (phase u i))=0 := by
      apply if_neg
      intro hh
      exact h (lt_of_le_of_lt hh.1 hh.2)
    simp [eq0,tendsto_const_nhds]

def evenRows := [e0,e1,e2,e3]
def oddRows := [o0,o1,o2]
def rows (odd : Bool) := if odd then oddRows else evenRows

inductive Partition : List Branch → ℝ → ℝ → Prop
  | nil (a : ℝ) : Partition [] a a
  | cons {a b : ℝ} {r : Branch} {rs : List Branch} :
    L r=a → L r<H r → Partition rs (H r) b → Partition (r::rs) a b

theorem spans (odd : Bool) : Partition (rows odd) 0 2 := by
  have w {r : Branch} (hr : r∈table) : L r<H r := by
    have h := List.all_eq_true.mp headers r hr
    simp only [header,Bool.and_eq_true] at h
    have x := read_nn h.1.1.2
    rw [read_sub,read_scale,read_sub,show readQ (1,0)=1 by simp [readQ]] at x
    norm_num at x
    unfold L H;linarith
  cases odd
  · refine .cons (by simp [L,e0,readQ]) (w (by simp [table])) ?_
    refine .cons rfl (w (by simp [table])) ?_
    refine .cons rfl (w (by simp [table])) ?_
    refine .cons rfl (w (by simp [table])) ?_
    rw [show H e3=2 by simp [H,e3,readQ]]
    exact .nil _
  · refine .cons (by simp [L,o0,readQ]) (w (by simp [table])) ?_
    refine .cons rfl (w (by simp [table])) ?_
    refine .cons rfl (w (by simp [table])) ?_
    rw [show H o2=2 by simp [H,o2,readQ]]
    exact .nil _

def branchMass (rs : List Branch) (dir y e : ℝ) :=
  (rs.map (fun r => mass r dir y e)).sum
def window (rs : List Branch) (dir y e t : ℝ) :=
  (rs.map (fun r => ind (inside r dir y e t))).sum

theorem part_bound {rs : List Branch} {a b : ℝ} (hp : Partition rs a b) : a≤b := by
  induction hp with
  | nil => exact le_rfl
  | cons q h _ ih => exact q ▸ h.le.trans ih

theorem window_limit {rs : List Branch} {a b e : ℝ} (hp : Partition rs a b)
    (ha : 0≤a) (hb : b≤2) (he : 0≤e) (dir y u : ℝ) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, window rs dir y e (phase u i))/n)
      atTop (𝓝 (branchMass rs dir y e)) := by
  induction hp with
  | nil => simp [window,branchMass,tendsto_const_nhds]
  | @cons a b r rs q h rest ih =>
    have hh := trimmed_limit (r:=r) (by linarith) ((part_bound rest).trans hb) he dir y u
    have k := hh.add (ih (by linarith) hb)
    simpa only [branchMass,window,List.map_cons,List.sum_cons,sum_add_distrib,add_div] using k

def admissible (rs : List Branch) (y : ℝ) := ∀ r ∈ rs, regular r y

theorem mass_cont {rs : List Branch} {y dir : ℝ} (hd : dir≠0)
    (h : admissible rs y) : ContinuousAt (branchMass rs dir y) 0 := by
  induction rs with
  | nil => exact continuousAt_const
  | cons a rs ih =>
    exact (continuous_mass a dir y hd (h a (by simp))).add
      (ih (fun r hr => h r (by simp [hr])))

theorem total_mass {rs : List Branch} {a b y : ℝ} (hp : Partition rs a b)
    (hy : admissible rs y) :
    branchMass rs 1 y 0+branchMass rs (-1) y 0=(b-a)/2 := by
  induction hp with
  | nil => simp [branchMass]
  | @cons a b r rs q h rest ih =>
    have v := hy r (by simp)
    have c := complement (L r) (H r) (gradient r) (y-offset r) h.le
      (v.imp_right sub_ne_zero.mpr)
    have k := ih (fun z hz => hy z (by simp [hz]))
    change (mass r 1 y 0 + branchMass rs 1 y 0)+(mass r (-1) y 0+branchMass rs (-1) y 0)=_
    simp only [mass,add_zero,sub_zero,one_mul,neg_mul]
    linarith

end PathLaw
