import PartsA29
import PartsX29
import PartsY29
import PartsZ29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

def diskMap29 (p : ℂ) (w : C4) : C4 := (rowA29 p w,rowX29 p w,rowY29 p w,rowZ29 p w)
def embed29 (w : Output4) : C4 := (w.1,w.2.1,w.2.2.1,w.2.2.2)
def extract29 (w : C4) : Output4 := (w.1.re,w.2.1.re,w.2.2.1.re,w.2.2.2.re)

theorem real_left29 (w : Output4) : extract29 (embed29 w)=w := by
  simp [extract29,embed29]

theorem norm_embed29 (w : Output4) : ‖embed29 w‖=‖w‖ := by
  simp only [embed29,Prod.norm_def,Complex.norm_real]

theorem embed_sub29 (v w : Output4) : embed29 (v-w)=embed29 v - embed29 w := by
  simp [embed29]

theorem disk_maps29 {p : ℂ} (hp : ‖p‖≤251/2000) {w : C4} (hw : Box29 w) :
    Box29 (diskMap29 p w) :=
  ⟨boundA29.val p hp w hw,boundX29.val p hp w hw,
    boundY29.val p hp w hw,boundZ29.val p hp w hw⟩

theorem disk_lip29 {p : ℂ} (hp : ‖p‖≤251/2000) {u v : C4} (hu : Box29 u) (hv : Box29 v) :
    ‖diskMap29 p u - diskMap29 p v‖ ≤ 31/4 * ‖p‖ * ‖u-v‖ := by
  simp only [diskMap29,Prod.mk_sub_mk,Prod.norm_def,max_le_iff]
  exact ⟨tail_boundA29.contract (r:=ca) p hp u v hu hv,tail_boundX29.contract (r:=cx) p hp u v hu hv,
    tail_boundY29.contract (r:=cy) p hp u v hu hv,tail_boundZ29.contract (r:=cz) p hp u v hu hv⟩

theorem disk_diff29 (u : ℂ→C4) (h : Differentiable ℂ u) :
    Differentiable ℂ (fun p => diskMap29 p (u p)) :=
  (boundA29.hol u h).prodMk ((boundX29.hol u h).prodMk
    ((boundY29.hol u h).prodMk (boundZ29.hol u h)))

theorem disk_zero29 : Box29 0 := by
  norm_num [Box29]

theorem box_norm29 {w : C4} (h : Box29 w) : ‖w‖ ≤ 4 := by
  simp only [Prod.norm_def,max_le_iff]
  exact ⟨h.1.trans (by norm_num),h.2.1.trans (by norm_num),h.2.2.1.trans (by norm_num),h.2.2.2⟩
#print axioms disk_lip29
#print axioms disk_maps29
end
end LimitPath
