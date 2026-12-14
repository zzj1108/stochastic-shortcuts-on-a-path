import Hull4
import Hull5
import Hull6
import Hull7
import Hull8
import Hull9
import Hull10
import Hull11
import Hull12
import Hull13
import Hull14
import Hull15
import Hull16
import Hull17
import Diagram
import Obstruction
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Packed
open Finset

noncomputable section

theorem by_states (n : Nat) (e f g : Edge) (p : ℝ) :
    expected (score n e f g) p =
      p*(1-p)^2*saving n (table n [e]) +
      p*(1-p)^2*saving n (table n [f]) +
      p*(1-p)^2*saving n (table n [g]) +
      p^2*(1-p)*saving n (table n [f,e]) +
      p^2*(1-p)*saving n (table n [g,e]) +
      p^2*(1-p)*saving n (table n [g,f]) +
      p^3*saving n (table n [g,f,e]) := by
  simp only [expected,score,table,Nat.cast_add];ring

theorem tiny {n : Nat} (hn : n<4) : ¬ returns n := by
  rintro ⟨v,p,q,r,_,_,_,_,⟨⟨e,f,g,h,_⟩,_⟩,_⟩
  unfold legal ok idx at h
  omega

theorem no_smaller {n : Nat} (h : n<18) : ¬ returns n := by
  by_cases t : n<4
  · exact tiny t
  have split : n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact noReturn4
  · exact noReturn5
  · exact noReturn6
  · exact noReturn7
  · exact noReturn8
  · exact noReturn9
  · exact noReturn10
  · exact noReturn11
  · exact noReturn12
  · exact noReturn13
  · exact noReturn14
  · exact noReturn15
  · exact noReturn16
  · exact noReturn17

theorem witnessA : legal 18 (2,10) (2,15) (6,15) ∧ score 18 (2,10) (2,15) (6,15)=V5 := by
  have h : legal 18 (2,10) (2,15) (6,15) := by unfold legal ok;decide
  exact ⟨h,(packed_score (by decide : 18≤18) h.1 h.2.1 h.2.2.1).symm.trans (by decide +kernel)⟩

theorem witnessB : legal 18 (2,10) (2,15) (7,15) ∧ score 18 (2,10) (2,15) (7,15)=V6 := by
  have h : legal 18 (2,10) (2,15) (7,15) := by unfold legal ok;decide
  exact ⟨h,(packed_score (by decide : 18≤18) h.1 h.2.1 h.2.2.1).symm.trans (by decide +kernel)⟩

theorem difference (p : ℝ) :
    expected V5 p - expected V6 p = 2*p*(3*p-2)*(7*p-6) := by
  norm_num [expected,V5,V6];ring

theorem reentry_window {p : ℝ} (h : 0<p) (k : p<1) :
    (optimal 18 V5 p ↔ r4≤odds p ∧ (p≤2/3 ∨ 6/7≤p)) ∧
    (optimal 18 V6 p ↔ 2/3≤p ∧ p≤6/7) := by
  have hp := sub_pos.mpr k
  have i : odds p≤2 ↔ p≤2/3 := by
    rw [odds,div_le_iff₀ hp];constructor <;> intro z <;> linarith only [z]
  have j : 6≤odds p ↔ 6/7≤p := by
    rw [odds,le_div_iff₀ hp];constructor <;> intro z <;> linarith only [z]
  have a : 2≤odds p ↔ 2/3≤p := by
    rw [odds,le_div_iff₀ hp];constructor <;> intro z <;> linarith only [z]
  have b : odds p≤6 ↔ p≤6/7 := by
    rw [odds,div_le_iff₀ hp];constructor <;> intro z <;> linarith only [z]
  rw [phase_diagram V5 h k,phase_diagram V6 h k]
  norm_num [diagram,V0,V1,V2,V3,V4,V5,V6,i,j,a,b]

theorem reentry : returns 18 := by
  refine ⟨V5,3/5,3/4,7/8,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
  · apply (reentry_window (by norm_num) (by norm_num)).1.mpr
    have d : r4 ≤ 3/2 := (compare4 (x:=3/2) (by norm_num)).2.mp (by norm_num [val,V4,V5])
    exact ⟨d.trans (by norm_num [odds]),Or.inl (by norm_num)⟩
  · rw [(reentry_window (by norm_num) (by norm_num)).1]
    norm_num
  · apply (reentry_window (by norm_num) (by norm_num)).1.mpr
    exact ⟨thresholds.2.2.2.2.2.le.trans (by norm_num [odds]),Or.inr (by norm_num)⟩

theorem first_return : returns 18 ∧ ∀ n, n<18 → ¬ returns n :=
  ⟨reentry,fun _ h => no_smaller h⟩

theorem endpoints (a : P) :
    (optimal 18 a 0 ↔ feasible 18 a) ∧
    (optimal 18 a 1 ↔ feasible 18 a ∧ a.u=505) := by
  have bound (v : P) (fv : feasible 18 v) : v.u≤505 := by
    obtain ⟨u,hu,_,_,d⟩ := census18 v fv
    have cap : ∀ w∈L18, w.u≤505 := by decide +kernel
    exact d.trans (cap u hu)
  have f : feasible 18 V5 := ⟨_,_,_,witnessA⟩
  constructor
  · simp [optimal,expected]
  · simp only [optimal,expected,sub_self,zero_pow,one_pow,mul_zero,zero_mul,zero_add,one_mul,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,Nat.cast_le]
    constructor
    · rintro ⟨fa,q⟩
      exact ⟨fa,le_antisymm (bound _ fa) (q V5 f)⟩
    · rintro ⟨fa,u⟩
      exact ⟨fa,fun w fw => (bound w fw).trans u.ge⟩

#print axioms endpoints
#print axioms by_states
#print axioms witnessA
#print axioms witnessB
#print axioms difference
#print axioms reentry_window
#print axioms first_return
end
end Packed
