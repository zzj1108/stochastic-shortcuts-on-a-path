import Value16
import Attained16
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

theorem ordered16 (o : region16 a b c d) :
    0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<1 ∧ b-a<d-c := by
  simp only [region16,around16,abs_le] at o
  repeat' first | constructor | linarith

theorem endpoint_split16 :
    ∃ a b c d : ℝ, region16 a b c d ∧ Locate16 a b c d ∧
    (0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<1 ∧ b-a<d-c) ∧
    Strict16 (braid a b c d) ∧
    (number16-1/(4*10^24)≤energy (braid a b c d) (1/4) ∧ energy (braid a b c d) (1/4)≤number16) ∧
    (∀ v∈hubSet,energy (braid a b c d) (1/4)+153/1000000<energy v (1/4)) ∧
    (∀ v∈wideSet,energy (braid a b c d) (1/4)+85/1000000<energy v (1/4)) ∧
    (∀ i j k l x y : ℝ, zone16 i j k l x y →
      energy (braid a b c d) (1/4)+norm16 (i-a) (j-b) (k-c) (l-d)/48+
        3/4000*(|x-i|+|y-l|)≤energy (layout16 i j k l x y) (1/4)) ∧
    (∀ i j k l x y : ℝ, zone16 i j k l x y →
      energy (layout16 i j k l x y) (1/4)≤energy (braid a b c d) (1/4) →
      i=a ∧ j=b ∧ k=c ∧ l=d ∧ x=a ∧ y=d) := by
  obtain ⟨a,b,c,d,h⟩:=core_exists16
  exact ⟨a,b,c,d,h.1,pinpoint16 h,ordered16 h.1,local16 h,bounds16 h,
    (wins16 h).1,(wins16 h).2,fun _ _ _ _ _ _ g=>sharp16 h g,fun _ _ _ _ _ _ g=>rigid16 h g⟩

#print axioms Net.cross16
#print axioms collapse16
#print axioms saves16
#print axioms force16
#print axioms strong16
#print axioms local16
#print axioms improved16
#print axioms endpoint_split16
end
end LimitPath
