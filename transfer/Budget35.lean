import ChambersMain
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace LimitPath
noncomputable section
namespace Budget35
open Split33 Spread32

def totalRate (p : Rate) := p 0+p 1+p 2
def pairMass (p : Rate) := p 0*p 1+p 0*p 2+p 1*p 2
def mean (p : Rate) := totalRate p/3
def spread (p : Rate) := 3*(mean p)^2-pairMass p
def deficit (p : Rate) := (mean p)^3-p 0*p 1*p 2
def uniform (s : ℝ) : Rate := fun _=>s/3
def focus (s : ℝ) : Rate := fun i=>if i=0 then s else 0
def Positive (p : Rate) := ∀ i, 0≤p i
def Balanced (p : Rate) := p 0=p 1 ∧ p 1=p 2
def Concentrated (p : Rate) :=
  (p 0=0 ∧ p 1=0) ∨ (p 0=0 ∧ p 2=0) ∨ (p 1=0 ∧ p 2=0)

variable {p : Rate}
theorem feasible (h : Positive p) (b : totalRate p≤1) (i : Fin 3) : InUnit (p i) := by
  refine ⟨h i,?_⟩
  unfold totalRate at b
  rcases cover3 0 1 2 i (by unfold Order3;decide) with rfl|rfl|rfl <;>
    linarith only [b,h 0,h 1,h 2]

theorem spread_formula (p : Rate) :
    spread p=((p 0-p 1)^2+(p 1-p 2)^2+(p 0-p 2)^2)/6 := by
  unfold spread mean totalRate pairMass
  ring

theorem spread_nonneg (p : Rate) : 0≤spread p := by
  rw [spread_formula];positivity

theorem spread_zero (p : Rate) : spread p=0 ↔ Balanced p := by
  rw [spread_formula]
  constructor
  · intro e
    refine ⟨?_,?_⟩ <;> nlinarith only [e,sq_nonneg (p 0-p 1),sq_nonneg (p 1-p 2),sq_nonneg (p 0-p 2)]
  · rintro ⟨u,v⟩;rw [u,v];ring

theorem mass_nonneg (h : Positive p) : 0≤pairMass p :=
  add_nonneg (add_nonneg (mul_nonneg (h 0) (h 1)) (mul_nonneg (h 0) (h 2))) (mul_nonneg (h 1) (h 2))

theorem mass_zero (h : Positive p) : pairMass p=0 ↔ Concentrated p := by
  unfold pairMass Concentrated
  constructor
  · intro e
    have f:=mul_nonneg (h 0) (h 1)
    have g:=mul_nonneg (h 0) (h 2)
    have k:=mul_nonneg (h 1) (h 2)
    have a:=mul_eq_zero.mp (show p 0*p 1=0 by linarith)
    have b:=mul_eq_zero.mp (show p 0*p 2=0 by linarith)
    have c:=mul_eq_zero.mp (show p 1*p 2=0 by linarith)
    tauto
  · rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩) <;> simp [a,b]

theorem ordered_schur {x y z : ℝ} (a : x≤y) (b : y≤z) (c : 0≤x) :
    0≤(x+y+z)^3-4*(x+y+z)*(x*y+x*z+y*z)+9*x*y*z := by
  have m:=mul_nonneg (sq_nonneg (z-y)) (show 0≤z+y-x by linarith)
  have n:=mul_nonneg c (mul_nonneg (sub_nonneg.mpr a) (show 0≤z-x by linarith))
  linarith only [m,n]

theorem schur {x y z : ℝ} (a : 0≤x) (b : 0≤y) (c : 0≤z) :
    0≤(x+y+z)^3-4*(x+y+z)*(x*y+x*z+y*z)+9*x*y*z := by
  rcases le_total x y with i|i
  · rcases le_total y z with j|j
    · exact ordered_schur i j a
    rcases le_total x z with k|k
    · linarith only [ordered_schur k j a]
    · linarith only [ordered_schur k i c]
  · rcases le_total x z with j|j
    · linarith only [ordered_schur i j b]
    rcases le_total y z with k|k
    · linarith only [ordered_schur k j b]
    · linarith only [ordered_schur k i c]

theorem deficit_range (h : Positive p) (b : totalRate p≤1) :
    0≤deficit p ∧ deficit p≤4/9*spread p := by
  constructor
  · have v : 0≤p 0+4*(p 1+p 2):=by linarith only [h 0,h 1,h 2]
    unfold deficit mean totalRate
    linarith only [mul_nonneg (sq_nonneg (p 0-(p 1+p 2)/2)) v,
       mul_nonneg (h 0) (sq_nonneg (p 1-p 2))]
  · have g:=mul_le_mul_of_nonneg_right b (spread_nonneg p)
    unfold spread mean totalRate pairMass at g
    unfold deficit spread mean totalRate pairMass
    linarith only [schur (h 0) (h 1) (h 2),g]

#print axioms deficit_range
#print axioms mass_zero
#print axioms spread_zero
end Budget35
end
end LimitPath
