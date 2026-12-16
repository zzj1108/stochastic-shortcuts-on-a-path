import Localize20
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

variable {a b c d s t p : ℝ}
def range20 (a b c d s t : ℝ) :=
 region20 a b c d ∧ 0≤s ∧ s≤56/10000 ∧ 0≤t ∧ t≤56/10000
theorem comparison20 (h : range20 a b c d s t)
 (x y i j k l : ℝ) (hp : prob16 p)
 (v : shortLeft i j k l)
 (z : q19 p i j k l+(s+t)/200 ≤ q19 p a b c d+
 panelGain16 p a b c y y x+panelGain16 p (1-d) (1-c) (1-b) (1-x) (1-a) (1-y))
 (hs : |x-a|=s) (ht : |y-d|=t)
 {e : ℝ} (hw : Near20 (layout16 a b c d x y) p e) : s+t≤200*e := by
 obtain ⟨o,sl,sr,tl,tr⟩:=h
 have od:=order20 o
 have he:=hw.2 _ (skew_bound v (p:=0) le_rfl zero_le_one).1
 rw [formula19 v] at he
 simp only [region20,near20,abs_le] at o
 have xa:=abs_le.mp hs.le
 have yd:=abs_le.mp ht.le
 have pos : 0<p := by linarith [hp.1]
 have ce:=collapse16 (a:=a) (b:=b) (c:=c) (d:=d) (x:=x) (y:=y) p pos.le
   (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
   (by unfold safe16;repeat' first | constructor | linarith)
   (by unfold safe16;repeat' first | constructor | linarith)
 change energy (braid a b c d) p + _ ≤ _ at ce
 rw [formula19 od] at ce
 have g : s+t≤200*e := by
   apply le_of_mul_le_mul_left _ pos
   linarith only [ce,he,mul_le_mul_of_nonneg_left z pos.le]
 exact g
end
end LimitPath
