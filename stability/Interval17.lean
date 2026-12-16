import Budget17
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
variable {w : Trio} {p : ℝ}

def width17 (p : ℝ) := (67014/10^5-(ceiling17 (odds17 p)+1/20000))/(2427/10^4)

def Centered17 (w : Trio) :=
  ∀ i j, (w i).1<499/1000 ∧ 501/1000<(w i).2 ∧ 19/100<(w i).2-(w j).1

theorem broad17 (v : w∈box 3) (l : 0<p) (u : p≤2/5)
    (g : S w≤ceiling17 (odds17 p)+1/20000) :
    7/1000<width17 p ∧ ∀ i j, width17 p≤(w i).2-(w j).1 := by
  obtain ⟨a,b⟩:=odds_range17 l u
  have h:=ceiling_mono17 a b
  have z : ceiling17 (odds17 p)+1/20000<67014/10^5-(2427/10^4)*(7/1000):=by
    apply lt_of_le_of_lt (add_le_add_right h _)
    norm_num [ceiling17]
  have q : S w<67014/10^5:=by linarith
  unfold width17
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0:ℝ)<2427/10^4)];linarith
  · intro i j
    exact le_trans (div_le_div_of_nonneg_right (sub_le_sub_left g _) (by norm_num))
      (intersection17 v q i j)

theorem centered17 (v : w∈box 3) (l : 0<p) (u : p≤1/4)
    (g : S w≤ceiling17 (odds17 p)+1/20000) : Centered17 w := by
  have b : odds17 p≤1/3:=by
    unfold odds17
    rw [div_le_iff₀ (show 0<1-p by linarith)]
    linarith
  apply pin17 straight_area v
  apply lt_of_le_of_lt g
  apply lt_of_le_of_lt (add_le_add_right (ceiling_mono17 (odds_range17 l (by linarith)).1 b) _)
  norm_num [ceiling17]

#print axioms broad17
#print axioms centered17
end
end LimitPath
