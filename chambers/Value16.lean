import Strict16
import SkewMain
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def number16 : ℝ :=
  47998431481583441913928919278961370553/192000000000000000000000000000000000000
theorem value16 :
    area base+quart16 ax16 bx16 cx16 dx16/4=number16 ∧
    number16+1/10^14<energy last15.plan (1/4) := by
  have o : region16 (174771/10^6) (281289/10^6) (681191/10^6) (832689/10^6):=by
    norm_num [region16,around16]
  have e : last15.plan=braid (174771/10^6) (281289/10^6) (681191/10^6) (832689/10^6):=by
    norm_num [Trial15.plan,last15]
  rw [e,quarter16 (order16 o),straight_area]
  norm_num [number16,quart16,lineS,lineU,twoPart16,part,gain,tollIn,ax16,bx16,cx16,dx16]

theorem bounds16 (h : CoreBest16 a b c d) :
    number16-1/(4*10^24) ≤ energy (braid a b c d) (1/4) ∧
    energy (braid a b c d) (1/4) ≤ number16 := by
  rw [quarter16 (order16 h.1)]
  have u:=strong16 center16 h.1
  have w:=tangent16 (a-ax16) (b-bx16) (c-cx16) (d-dx16)
  have i:=norm_nn16 (a-ax16) (b-bx16) (c-cx16) (d-dx16)
  have g:=h.2 _ _ _ _ center16
  constructor <;> linarith only [value16.1,u,w,i,g]

theorem improved16 (h : CoreBest16 a b c d) :
    energy (braid a b c d) (1/4)+1/10^14<energy last15.plan (1/4) :=
  lt_of_le_of_lt (add_le_add (bounds16 h).2 le_rfl) value16.2

theorem wins16 (h : CoreBest16 a b c d) :
    (∀ v∈hubSet,energy (braid a b c d) (1/4)+153/1000000<energy v (1/4)) ∧
    (∀ v∈wideSet,energy (braid a b c d) (1/4)+85/1000000<energy v (1/4)) := by
  have u : energy (braid a b c d) (1/4)<energy last15.plan (1/4):=
    lt_trans (lt_add_of_pos_right _ (by norm_num : (0:ℝ)<1/10^14)) (improved16 h)
  exact ⟨fun v g=>lt_trans (add_lt_add_of_lt_of_le u le_rfl) (quarter_hubs15 v g),
    fun v g=>lt_trans (add_lt_add_of_lt_of_le u le_rfl) (quarter_wide15 v g)⟩
#print axioms bounds16
#print axioms improved16
#print axioms wins16
end
end LimitPath
