import Rates33
import Witness32
import Locate16
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Split33
open Spread32

abbrev Site := Fin 4 → ℝ
def site (a b c d : ℝ) : Site := fun i => if i=0 then a else if i=1 then b else if i=2 then c else d
def wire (X : Site) := braid (X 0) (X 1) (X 2) (X 3)
def refSite := site ax16 bx16 cx16 dx16
def Region (X : Site) := region16 (X 0) (X 1) (X 2) (X 3)
def Within (X Y : Site) (d : ℝ) := ∀ i, |X i-Y i| ≤ d
def Tight (X : Site) := Within X refSite (1/10^6)
def sq (X Y : Site) := norm16 (Y 0-X 0) (Y 1-X 1) (Y 2-X 2) (Y 3-X 3)
def midpoint (X Y : Site) : Site := fun i=>(X i+Y i)/2
variable {X Y Z : Site} {p : Rate} {e f : ℝ}
theorem four (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
theorem within4 (h : |X 0-Y 0|≤e) (i : |X 1-Y 1|≤e) (j : |X 2-Y 2|≤e)
    (k : |X 3-Y 3|≤e) : Within X Y e := by
  intro l; rcases four l with rfl|rfl|rfl|rfl <;> assumption

theorem Within.sym (h : Within X Y e) : Within Y X e :=
  fun i=>by rw [abs_sub_comm];exact h i

theorem Within.add (h : Within X Y e) (k : Within Y Z f) : Within X Z (e+f) :=
  fun i => (abs_sub_le ..).trans (add_le_add (h i) (k i))

theorem Within.wires (h : Within X Y e) : Spread32.Near (wire X) (wire Y) e := by
  intro i
  rcases cover3 0 1 2 i (by unfold Order3;decide) with rfl|rfl|rfl
  · exact ⟨h 0,h 2⟩
  · exact ⟨h 0,h 3⟩
  · exact ⟨h 1,h 3⟩

theorem center_region (h : Within X refSite (6/10^4)) : Region X := by
  have r : |X 0-ax16|≤6/10^4 ∧ |X 1-bx16|≤6/10^4 ∧ |X 2-cx16|≤6/10^4 ∧
      |X 3-dx16|≤6/10^4 := ⟨h 0,h 1,h 2,h 3⟩
  simp only [Region,region16,around16,ax16,bx16,cx16,dx16,abs_le] at r ⊢
  repeat' first | constructor | linarith only [r]

theorem Tight.region (h : Tight X) : Region X := center_region fun i => (h i).trans (by norm_num)

theorem Tight.mid (h : Tight X) (k : Tight Y) : Tight (midpoint X Y) := by
  intro i
  rw [midpoint,abs_le]
  constructor <;> linarith only [abs_le.mp (h i),abs_le.mp (k i)]

theorem Region.mem (h : Region X) : wire X ∈ box 3 :=
  (skew_bound (order16 h) (p:=0) le_rfl zero_le_one).1

theorem largest (X Y : Site) :
    ∃ d : ℝ, 0 ≤ d ∧ Within X Y d ∧ d^2 ≤ sq X Y := by
  obtain ⟨i,_,k⟩:=Finset.exists_max_image Finset.univ (fun j=>|X j-Y j|) Finset.univ_nonempty
  refine ⟨_,abs_nonneg (X i-Y i),fun j=>k j (Finset.mem_univ _),?_⟩
  rw [sq_abs];unfold sq norm16
  rcases four i with rfl|rfl|rfl|rfl <;>
    linarith only [sq_nonneg (X 0-Y 0),sq_nonneg (X 1-Y 1),sq_nonneg (X 2-Y 2),sq_nonneg (X 3-Y 3)]

#print axioms largest
#print axioms center_region
end Split33
end
end LimitPath
