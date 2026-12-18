import Bend019
import Bend119
import Bend219
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

variable {a b c d i j k l p : ℝ}
theorem mid19 (f : region19 a b c d) (g : region19 i j k l) :
 region19 ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2) := by
 simp only [region19,near19,abs_le] at *
 repeat' first | constructor | linarith

theorem strong19 (hp : prob16 p) (f : region19 a b c d) (g : region19 i j k l) :
 2*q19 p ((a+i)/2) ((b+j)/2) ((c+k)/2) ((d+l)/2)+norm16 (i-a) (j-b) (k-c) (l-d)/16 ≤
 q19 p a b c d + q19 p i j k l := by
 have h:=mid19 f g
 have e:=block19 hp (Bend019.gap h) (Bend119.gap h) (Bend219.gap h)
 unfold q19 mix19
 unfold mix19 at e
 linarith only [e]
theorem variation19 (hp : prob16 p) (f : region19 a b c d) (g : region19 i j k l)
 (u : Best (braid a b c d) p) :
 energy (braid a b c d) p+p*norm16 (i-a) (j-b) (k-c) (l-d)/16 ≤ energy (braid i j k l) p := by
 have m:=order19 (mid19 f g)
 have q:=u.2 _ (skew_bound m (p:=0) le_rfl zero_le_one).1
 rw [formula19 (order19 f),formula19 m] at q
 rw [formula19 (order19 f),formula19 (order19 g)]
 linarith only [q,mul_le_mul_of_nonneg_left (strong19 hp f g) (show 0≤p by linarith [hp.1])]
theorem same19 (hp : prob16 p) (f : region19 a b c d) (g : region19 i j k l)
 (u : Best (braid a b c d) p) (v : Best (braid i j k l) p) :
 i=a ∧ j=b ∧ k=c ∧ l=d := by
 have z : norm16 (i-a) (j-b) (k-c) (l-d) ≤ 0 := by
   apply le_of_mul_le_mul_left _ (show 0<p by linarith [hp.1])
   linarith only [variation19 hp f g u,v.2 _ u.1]
 unfold norm16 at z
 refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [z,sq_nonneg (i-a),sq_nonneg (j-b),sq_nonneg (k-c),sq_nonneg (l-d)]
#print axioms strong19
#print axioms variation19
#print axioms same19
end
end LimitPath
