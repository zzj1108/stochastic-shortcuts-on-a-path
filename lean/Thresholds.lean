import FiniteChecks
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Shortcuts

-- Replacing a profile sacrifices L units of solo benefit and gains H joint units.
-- For p=on/(on+off) the comparison is p*H versus (1-p)*L.
theorem crossover (a b : Profile) (L H on off : Nat)
    (solo : a.solo = b.solo + L) (joint : b.joint = a.joint + H) :
    (score a on off ≤ score b on off ↔ off*L ≤ on*H) ∧
    (score b on off ≤ score a on off ↔ on*H ≤ off*L) := by
  simp only [score,solo,joint,Nat.mul_add]
  omega

theorem equal_at_crossing (a b : Profile) (L H : Nat)
    (solo : a.solo = b.solo + L) (joint : b.joint = a.joint + H) :
    score a L H = score b L H := by
  have c := crossover a b L H L H solo joint
  have same : H*L = L*H := Nat.mul_comm _ _
  exact Nat.le_antisymm (c.1.mpr (by omega)) (c.2.mpr (by omega))

-- A certificate at the two ends of a probability interval controls all rational
-- weights between them. Feasible profiles need not be explicitly enumerated here.
theorem early_interval (a b : Profile) (L H on off : Nat)
    (hL : 0<L) (solo : b.solo≤a.solo) (endpoint : score b L H≤score a L H)
    (early : on*H≤off*L) : score b on off≤score a on off := by
  by_cases hj : b.joint≤a.joint
  · exact boundScore b a on off solo hj
  · let loss := a.solo-b.solo
    let gain := b.joint-a.joint
    have es : a.solo=b.solo+loss := by dsimp [loss]; omega
    have ej : b.joint=a.joint+gain := by dsimp [gain]; omega
    have v := (crossover a b loss gain L H es ej).2.mp endpoint
    have h₁ := Nat.mul_le_mul_left on v
    have h₂ := Nat.mul_le_mul_right loss early
    have bound : L*(on*gain) ≤ L*(off*loss) := by
      calc
        L*(on*gain) = on*(L*gain) := by ac_rfl
        _ ≤ on*(H*loss) := h₁
        _ = (on*H)*loss := by ac_rfl
        _ ≤ (off*L)*loss := h₂
        _ = L*(off*loss) := by ac_rfl
    apply (crossover a b loss gain on off es ej).2.mpr
    exact Nat.le_of_mul_le_mul_left bound hL

def initial8 : Profile := ⟨47,29⟩
def middle8 : Profile := ⟨46,30⟩
def last8 : Profile := ⟨43,31⟩

theorem witnesses8 :
    profile (n:=8) (1,5) (1,6) = initial8 ∧
    profile (n:=8) (0,6) (2,6) = middle8 ∧
    profile (n:=8) (0,5) (2,6) = last8 ∧
    valid (n:=8) (1,5) (1,6) = true ∧ valid (n:=8) (0,6) (2,6) = true ∧
    valid (n:=8) (0,5) (2,6) = true := by decide

theorem pareto8 : ∀ a b c d : Fin 8,
    valid (a,b) (c,d) = true →
    let s := profile (a,b) (c,d)
    (s.solo≤47 ∧ s.joint≤29) ∨ (s.solo≤46 ∧ s.joint≤30) ∨
    (s.solo≤43 ∧ s.joint≤31) := by decide

theorem compare8 (on off : Nat) :
    (score initial8 on off ≤ score middle8 on off ↔ off≤on) ∧
    (score middle8 on off ≤ score initial8 on off ↔ on≤off) ∧
    (score middle8 on off ≤ score last8 on off ↔ 3*off≤on) ∧
    (score last8 on off ≤ score middle8 on off ↔ on≤3*off) := by
  simp only [score,initial8,middle8,last8]
  omega

theorem optimum8 (a b c d : Fin 8) (hv : valid (a,b) (c,d) = true) (on off : Nat) :
    let s := profile (a,b) (c,d)
    (on≤off → score s on off≤score initial8 on off) ∧
    (off≤on → on≤3*off → score s on off≤score middle8 on off) ∧
    (3*off≤on → score s on off≤score last8 on off) := by
  dsimp only
  obtain ⟨ab,ba,bc,cb⟩ := compare8 on off
  rcases pareto8 a b c d hv with h|h|h
  · have b₁ := boundScore _ initial8 on off h.1 h.2
    exact ⟨fun _ => b₁, fun p _ => Nat.le_trans b₁ (ab.mpr p),
      fun p => Nat.le_trans (Nat.le_trans b₁ (ab.mpr (by omega))) (bc.mpr p)⟩
  · have b₂ := boundScore _ middle8 on off h.1 h.2
    exact ⟨fun p => Nat.le_trans b₂ (ba.mpr p), fun _ _ => b₂,
      fun p => Nat.le_trans b₂ (bc.mpr p)⟩
  · have b₃ := boundScore _ last8 on off h.1 h.2
    exact ⟨fun p => Nat.le_trans (Nat.le_trans b₃ (cb.mpr (by omega))) (ba.mpr p),
      fun _ p => Nat.le_trans b₃ (cb.mpr p), fun _ => b₃⟩

#print axioms crossover
#print axioms equal_at_crossing
#print axioms early_interval
#print axioms witnesses8
#print axioms pareto8
#print axioms compare8
#print axioms optimum8
end Shortcuts
