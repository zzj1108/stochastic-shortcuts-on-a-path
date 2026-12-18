import Anchor32
import Reverse32
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace LimitPath
noncomputable section
namespace Spread32

/-- Label 0 receives the smallest probability, label 1 the largest, label 2 the middle.
    Competitors are unrestricted labelled triples in the original path model. -/
def Straddles (p q r : ℝ) :=
  p≤r ∧ r≤q ∧ p≤P ∧ P≤q ∧ q-p≤1/10^10

variable {p q r h : ℝ}

theorem band_of (s : Straddles p q r) : Band (p-P) (q-P) (r-P) (q-p) := by
  obtain ⟨a,b,c,d,e⟩:=s
  exact ⟨by linarith,by linarith,by linarith,by linarith,by ring,e⟩

theorem straddle (s : Straddles p q r) :
    Prob p ∧ Prob q ∧ Prob r ∧ W∈box 3 ∧ ¬HasHub W ∧
    (∃ u, Wins u p q r) ∧
    (∀ v∈hubSet, expected W p q r + 1/10^34 + 16/10^6*(q-p) ≤ expected v p q r) ∧
    (∀ u, Wins u p q r → ¬HasHub u) := by
  have b:=band_of s
  have o:=b.valid
  have f := fun (v : Trio) (m : v∈hubSet) => all_hubs b m
  simp only [add_sub_cancel, show P+(p-P)=p by ring, show P+(q-P)=q by ring, show P+(r-P)=r by ring] at o f
  refine ⟨o.1,o.2.1,o.2.2,w_box,w_separate,exists_winner p q r,f,?_⟩
  intro u hu hh
  linarith only [hu.2 W w_box,f u ⟨hu.1,hh⟩,b.bounds.1]

theorem equal_rates (l : 1/10^30 ≤ h) (k : h≤1/10^10) :
    H∈hubSet ∧ expected H (P-h) (P-h) (P-h) + h/10000 ≤ expected W (P-h) (P-h) (P-h) := by
  refine ⟨h_ok,?_⟩
  unfold expected
  rw [h_scores straight_area,w_scores]
  exact reversal l k

/-- A reversal against the entire hub class, at unchanged mean. -/
theorem fixed_mean (l : 1/10^30 ≤ h) (a : p≤r) (b : r≤q)
    (m : p+q+r=3*(P-h)) (k : 3*h≤q-p) (e : q-p≤1/10^10) :
    H∈hubSet ∧ expected H (P-h) (P-h) (P-h)+h/10000 ≤ expected W (P-h) (P-h) (P-h) ∧
    (∀ v∈hubSet, expected W p q r + 1/10^34 + 16/10^6*(q-p) ≤ expected v p q r) ∧
    (∃ u, Wins u p q r) ∧ (∀ u, Wins u p q r → ¬HasHub u) := by
  have j:=equal_rates l (by linarith)
  have w:=straddle (p:=p) (q:=q) (r:=r) ⟨a,b,by linarith,by linarith,e⟩
  obtain ⟨_,_,_,_,_,v,f,g⟩:=w
  exact ⟨j.1,j.2,f,v,g⟩

theorem attainable (l : 1/10^30≤h) (k : 3*h≤1/10^10) :
    ∃ p q r : ℝ, Straddles p q r ∧ p+q+r=3*(P-h) ∧ q-p=3*h :=
  ⟨P-3*h,P,P,⟨by linarith,le_rfl,by linarith,le_rfl,by linarith⟩,by ring,by ring⟩

#print axioms straddle
#print axioms fixed_mean
#print axioms attainable
end Spread32
end
end LimitPath
