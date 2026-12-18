import Numbers32
import Labels32
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace LimitPath
noncomputable section
namespace Spread32

def H := triple Ha Hb Hc Hd

theorem h_scores (e : area base=1/3) : data H = Htab := by
  have ha : 0≤Ha:=by norm_num [Ha]
  have ab : Ha≤Hb:=by norm_num [Ha,Hb]
  have bc : Hb≤Hc:=by norm_num [Hb,Hc]
  have cd : Hc≤Hd:=by norm_num [Hc,Hd]
  have hd : Hd≤1:=by norm_num [Hd]
  simp only [data,H,triple0,triple1,triple2]
  rw [part_cost ha ab (bc.trans (cd.trans hd)),part_cost ha (ab.trans bc) (cd.trans hd),
    part_cost ha (ab.trans (bc.trans cd)) hd,
    open_pair (triple0 ..) (triple1 ..) ha ab bc (cd.trans hd),
    open_pair (triple0 ..) (triple2 ..) ha ab (bc.trans cd) hd,
    open_pair (triple1 ..) (triple2 ..) ha (ab.trans bc) cd hd,
    open_triple ha ab bc cd hd,e]
  norm_num [Htab,Ha,Hb,Hc,Hd,part,gain]

variable {a b c d e f g i r s : ℝ}
def Err4 (a b c d e f g i r : ℝ) := |a-e|≤r ∧ |b-f|≤r ∧ |c-g|≤r ∧ |d-i|≤r

theorem near_triple (w : Err4 a b c d e f g i r) :
    Near (triple a b c d) (triple e f g i) r := by
  intro j
  have q : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases q with rfl|rfl|rfl
  · exact ⟨w.1,w.2.1⟩
  · exact ⟨w.1,w.2.2.1⟩
  · exact ⟨w.1,w.2.2.2⟩

theorem Err4.trans (w : Err4 a b c d e f g i r) (h : Err4 e f g i Ha Hb Hc Hd s) :
    Err4 a b c d Ha Hb Hc Hd (r+s) :=
  ⟨(abs_sub_le a e Ha).trans (add_le_add w.1 h.1),
   (abs_sub_le b f Hb).trans (add_le_add w.2.1 h.2.1),
   (abs_sub_le c g Hc).trans (add_le_add w.2.2.1 h.2.2.1),
   (abs_sub_le d i Hd).trans (add_le_add w.2.2.2 h.2.2.2)⟩

theorem max_sq {m n q : ℝ} (h : m^2≤q) (f : n^2≤q) : (max m n)^2 ≤ q := by
  rcases le_total m n with k|k
  · rwa [max_eq_right k]
  · rwa [max_eq_left k]

theorem choose_error (a b c d e f g i : ℝ) :
    ∃ r, 0 ≤ r ∧ Err4 a b c d e f g i r ∧ r^2 ≤
      3*(a-e)^2+(b-f)^2+(c-g)^2+(d-i)^2 := by
  refine ⟨max (max |a-e| |b-f|) (max |c-g| |d-i|),?_,?_,?_⟩
  · exact (abs_nonneg _).trans ((le_max_left ..).trans (le_max_left ..))
  · exact ⟨(le_max_left ..).trans (le_max_left ..),(le_max_right ..).trans (le_max_left ..),
           (le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩
  · apply max_sq <;> apply max_sq <;> rw [sq_abs] <;>
      linarith only [sq_nonneg (a-e),sq_nonneg (b-f),sq_nonneg (c-g),sq_nonneg (d-i)]

#print axioms h_scores
#print axioms choose_error
end Spread32
end
end LimitPath
