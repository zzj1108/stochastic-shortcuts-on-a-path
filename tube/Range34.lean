import Margin34
import Range19
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

variable {a b c d s t p : ℝ}
def range34 (a b c d s t : ℝ) :=
 region34 a b c d ∧ 0≤s ∧ s≤56/10000 ∧ 0≤t ∧ t≤56/10000
open Tube34 Split33
def Robust34 (w : Trio) (r : ℝ) :=
 ∀ v∈box 3, ∀ d, Spread32.Near w v d → energy w r ≤ energy v r+36*Tube34.radius*d
theorem robust34 {w : Trio} {q : Rate} (h : Around q p) (hw : Win w q) :
    Robust34 w p := by
 intro v hv d e
 have k : Tube q:=⟨p,h⟩
 have u:=(abs_le.mp (Tube34.compare k.prob (diag_prob h.1) h.2 (Spread32.data_close e))).1
 rw [eq_diag,eq_diag] at u
 linarith only [u,hw.2 _ hv]
theorem comparison34 (h : range34 a b c d s t)
 (x y i j k l : ℝ) (hp : prob16 p)
 (v : shortLeft i j k l)
 (z : q19 p i j k l+(s+t)/1000 ≤ q19 p a b c d+
 panelGain16 p a b c y y x+panelGain16 p (1-d) (1-c) (1-b) (1-x) (1-a) (1-y))
 (hs : |x-a|=s) (ht : |y-d|=t)
 (move : Spread32.Near (layout16 a b c d x y) (braid i j k l) (2*(s+t)))
 (hw : Robust34 (layout16 a b c d x y) p) : x=a ∧ y=d := by
 obtain ⟨o,sl,sr,tl,tr⟩:=h
 have od:=order34 o
 have he:=hw _ (skew_bound v (p:=0) le_rfl zero_le_one).1 _ move
 rw [formula19 v] at he
 simp only [region34,near34,abs_le] at o
 have xa:=abs_le.mp hs.le
 have yd:=abs_le.mp ht.le
 have pos : 0<p := by linarith [hp.1]
 have ce:=collapse16 (a:=a) (b:=b) (c:=c) (d:=d) (x:=x) (y:=y) p pos.le
   (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
   (by unfold safe16;repeat' first | constructor | linarith)
   (by unfold safe16;repeat' first | constructor | linarith)
 change energy (braid a b c d) p + _ ≤ _ at ce
 rw [formula19 od] at ce
 have g : s+t≤0 := by
   unfold Tube34.radius at he
   linarith only [ce,he,mul_le_mul_of_nonneg_left z pos.le,
     mul_le_mul_of_nonneg_right hp.1 (add_nonneg sl tl),sl,tl]
 exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [hs,tl,g])),
        sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [ht,sl,g]))⟩

end
end LimitPath
