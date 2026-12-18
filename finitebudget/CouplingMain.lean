import ConcentrationMain
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
namespace Coupling39
open Many38
variable {k : ℕ} {Ω : Type} [Fintype Ω] {u : Layout k}
def line (x : ℝ) := 1/3+x*(single anchor-1/3)
def extra (t : List (Fin k)) := (t.length:ℝ)-1+emptyFlag t
def exactState (u : Layout k) (t : List (Fin k)) :=
  t=[] ∨ ∃ i, t=[i] ∧ u i=anchor
theorem gap (v : u∈box k) (t : List (Fin k)) :
    line t.length+extra t/30≤state u t := by
  unfold line extra
  linarith only [by_count v t]

theorem extra_pos (t : List (Fin k)) : 0≤extra t := by
  cases t <;> simp [extra,emptyFlag]

theorem tight (v : u∈box k) (t : List (Fin k)) :
    state u t=line t.length ↔ exactState u t := by
  match t with
  | [] =>
    have e : state u []=1/3:=straight_area
    simp [e,line,exactState]
  | [i] =>
    have e : line [i].length=single anchor:=by simp [line]
    rw [e]
    simp only [exactState,List.cons_ne_nil, false_or,List.cons.injEq,and_true,exists_eq_left]
    change single (u i)=single anchor ↔ _
    constructor
    · intro g;exact ⟨i,rfl,unique_anchor (valid_of_mem v i) g.le⟩
    · rintro ⟨j,rfl,g⟩;rw [g]
  | i::j::t =>
    have g : 0<extra (i::j::t):=by
      simp only [extra,List.length_cons,Nat.cast_add,Nat.cast_one,emptyFlag]
      linarith only [Nat.cast_nonneg (α:=ℝ) t.length]
    have e : line (i::j::t).length < state u (i::j::t):=by
      linarith only [g,gap v (i::j::t)]
    rw [iff_false_intro e.ne'];simp [exactState]

def marg (w : Ω → ℝ) (A : Ω → Finset (Fin k)) (i : Fin k) :=
  ∑ j, if i∈A j then w j else 0
def fee (w : Ω → ℝ) (A : Ω → Finset (Fin k)) (u : Layout k) :=
  ∑ j, w j*state u (A j).toList
def waste (w : Ω → ℝ) (A : Ω → Finset (Fin k)) :=
  ∑ j, w j*extra (A j).toList

variable {w : Ω → ℝ} {A : Ω → Finset (Fin k)}
theorem total (w : Ω → ℝ) (A : Ω → Finset (Fin k)) :
    ∑ i, marg w A i=∑ j, w j*((A j).toList.length:ℝ) := by
  unfold marg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_ite_mem Finset.univ (A j) (fun _=>w j)]
  simp [mul_comm]

theorem baseline (hw : ∑ j, w j=1) (A : Ω → Finset (Fin k)) :
    ∑ j, w j*line (A j).toList.length=Budget35.floorCost (∑ i, marg w A i) := by
  simp only [line,mul_add,←mul_assoc,Finset.sum_add_distrib,←Finset.sum_mul,hw,total,Budget35.floorCost]
  ring

theorem lower (v : u∈box k) (h : ∀ j,0≤w j) (hw : ∑ j,w j=1) (A : Ω → Finset (Fin k)) :
    Budget35.floorCost (∑ i,marg w A i)+waste w A/30≤fee w A u := by
  rw [←baseline hw A,waste,fee,Finset.sum_div,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  linarith only [mul_le_mul_of_nonneg_left (gap v (A j).toList) (h j)]

theorem optimal_iff (v : u∈box k) (h : ∀ j,0≤w j) (hw : ∑ j,w j=1) (A : Ω → Finset (Fin k)) :
    fee w A u=Budget35.floorCost (∑ i,marg w A i) ↔
      ∀ j, 0<w j → exactState u (A j).toList := by
  rw [←baseline hw A,fee,←sub_eq_zero,←Finset.sum_sub_distrib]
  have nn (j : Ω) (_ : j∈Finset.univ) :
      0≤w j*state u (A j).toList-w j*line (A j).toList.length := by
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_left _ (h j)
    linarith only [gap v (A j).toList,extra_pos (A j).toList]
  rw [Finset.sum_eq_zero_iff_of_nonneg nn]
  constructor
  · intro e j posj
    exact (tight v _).mp (mul_left_cancel₀ posj.ne' (sub_eq_zero.mp (e j (Finset.mem_univ _))))
  · intro e j _
    rcases (h j).eq_or_lt with z|z
    · simp [←z]
    · rw [(tight v _).mpr (e j z),sub_self]

def weights (p : Fin k → ℝ) : Option (Fin k) → ℝ
  | none=>1-∑ i,p i
  | some i=>p i
def active : Option (Fin k) → Finset (Fin k)
  | none=>∅
  | some i=>{i}
theorem exclusive (p : Fin k → ℝ) (h : ∀ i,0≤p i) (s : ∑ i,p i≤1) :
    (∀ j, 0≤weights p j) ∧ (∑ j, weights p j=1) ∧
    marg (weights p) active=p ∧ (fun _ : Fin k=>anchor)∈box k ∧
    fee (weights p) active (fun _=>anchor)=Budget35.floorCost (∑ i,p i) := by
  have a (j : Option (Fin k)) : 0≤weights p j:=by
    cases j with
    | none=>exact sub_nonneg.mpr s
    | some i=>exact h i
  have b : ∑ j,weights p j=1:=by rw [Fintype.sum_option];simp [weights]
  have c : marg (weights p) active=p:=by
    funext i
    rw [marg,Fintype.sum_option]
    simp [weights,active]
  have v : (fun _ : Fin k=>anchor)∈box k:=mem_of_valid fun _=>anchor_valid
  refine ⟨a,b,c,v,?_⟩
  have e:=(optimal_iff v a b active).mpr (by
    intro j _
    cases j <;> simp [exactState,active])
  rw [c] at e
  exact e

#print axioms tight
#print axioms total
#print axioms lower
#print axioms optimal_iff
#print axioms exclusive
end Coupling39
end
end LimitPath
