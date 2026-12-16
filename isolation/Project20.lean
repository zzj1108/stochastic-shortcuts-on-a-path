import Merge20
import Shift20
import Envelope20
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section
variable {p r e f a b c d x y : ℝ} {w u : Trio}

theorem forward20 (g : region20 a b c d) (hp : prob16 p) (hr : Prob r) :
 shortLeft a (b-(r-p)/64) c d ∧ shortLeft a (b+(r-p)/64) c d := by
 simp only [region20,near20,abs_le] at g
 unfold shortLeft Ordered4
 repeat' first | constructor | linarith only [g,hp.1,hp.2,hr.1,hr.2]

theorem local20 (g : region20 a b c d) (hp : prob16 p) (hr : Prob r) (l : 0<r)
 (h : Near20 (braid a b c d) p e) (k : Near20 (braid a b c d) r f) :
 (r-p)^2/400 ≤ e+f := by
 obtain ⟨A,B⟩:=forward20 g hp hr
 have bound (q t z : ℝ) (m : 0<q) (o : shortLeft a z c d)
    (v : Near20 (braid a b c d) q t) :
    q19 q a b c d-q19 q a z c d ≤ t := by
   have y:=v.2 _ (skew_bound o (p:=0) le_rfl zero_le_one).1
   rw [formula19 (order20 g),formula19 o] at y
   apply le_of_mul_le_mul_left _ m
   linarith only [y]
 have z : (r-p)^2/400 ≤ (q19 p a b c d - q19 p a (b-(r-p)/64) c d)+
   (q19 r a b c d - q19 r a (b+(r-p)/64) c d) :=
   Shift20.opposed (a:=a) (b:=b) (c:=c) (d:=d) (p:=p) (r:=r) g hp hr
 exact z.trans (add_le_add (bound p e _ (by linarith [hp.1]) A h) (bound r f _ l B k))

def Shadow20 (w : Trio) (a b c d e : ℝ) :=
 region20 a b c d ∧ ∀ q, Prob q →
 energy (braid a b c d) q ≤ energy w q+q*(200*e) ∧
 energy w q ≤ energy (braid a b c d) q+q*(200*e)

theorem inside20 (hp : prob16 p) (h : Near20 w p e) (f : Inside20 w) :
 ∃ a b c d, Shadow20 w a b c d e := by
 obtain ⟨i,j,k,o,a,b,c,d,x,y,g,m⟩:=f
 have eq (q : ℝ) := perm_energy (p:=q) o m
 have hw : Near20 (layout16 a b c d x y) p e := by
   refine ⟨?_,fun v hv=>by rw [← eq]; exact h.2 v hv⟩
   apply mem_of_valid
   intro u
   obtain ⟨I,J,K⟩:=m
   rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl
   · rw [I]; exact valid_of_mem h.1 _
   · rw [J]; exact valid_of_mem h.1 _
   · rw [K]; exact valid_of_mem h.1 _
 have l:=force20 hp g hw
 have mm : motion (braid a b c d) (layout16 a b c d x y) ≤ 200*e := by
   unfold motion
   rw [show List.finRange 3=[0,1,2] from rfl]
   simp [total,shift,braid,layout16,abs_sub_comm d y]
   exact l
 refine ⟨a,b,c,d,g.1,fun q hq=>?_⟩
 rw [eq]
 constructor
 · exact (continuum_motion _ _ hq).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left mm hq.1))
 · refine (continuum_motion (layout16 a b c d x y) (braid a b c d) hq).trans ?_
   rw [motion_rev20]
   exact add_le_add le_rfl (mul_le_mul_of_nonneg_left mm hq.1)

theorem project20 (hp : prob16 p) (h : Near20 w p e) (k : e≤1/5000000) :
 ∃ a b c d, Shadow20 w a b c d e := by
 have f : Admiss20 w p := ⟨h.1,fun v hv=>(h.2 v hv).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left k (prob20 hp).1))⟩
 rcases Audit18.sublevel20 hp f with l|l
 · exact inside20 hp h l
 · obtain ⟨a,b,c,d,g,j⟩:=inside20 hp (flip20 h) l
   refine ⟨a,b,c,d,g,fun q hq=>?_⟩
   simpa only [flip_energy] using j q hq

theorem shadow_near20 (z : Shadow20 w a b c d e) (h : Near20 w r f) (hr : Prob r) :
 Near20 (braid a b c d) r (f+200*e) := by
 refine ⟨(skew_bound (order20 z.1) (p:=0) le_rfl zero_le_one).1,fun v hv=>?_⟩
 linarith only [(z.2 r hr).1,h.2 v hv]

theorem robust20 (hp : prob16 p) (hr : Prob r) (l : 0<r)
 (h : Near20 w p e) (k : e≤1/5000000) (g : Near20 w r f) :
 (r-p)^2/400 ≤ 401*e+f := by
 obtain ⟨a,b,c,d,z⟩:=project20 hp h k
 linarith only [local20 z.1 hp hr l (shadow_near20 z h (prob20 hp)) (shadow_near20 z g hr)]

theorem anchor_loss20 (hp : prob16 p) (hr : Prob r) (l : 0<r)
 (h : Best w p) (g : Best u r) :
 energy u r+r*((r-p)^2/400) ≤ energy w r := by
 have t : Near20 w p 0 := ⟨h.1,fun v hv=>by simpa only [mul_zero,add_zero] using h.2 v hv⟩
 have z : Near20 w r ((energy w r-energy u r)/r) := by
   refine ⟨h.1,fun v hv=>?_⟩
   rw [mul_div_cancel₀ _ l.ne']
   linarith only [g.2 v hv]
 have y:=robust20 hp hr l t (by norm_num) z
 rw [mul_zero,zero_add,le_div_iff₀ l] at y
 linarith only [y]

theorem isolated20 (hp : prob16 p) (hr : Prob r) (l : 0<r)
 (h : Best w p) (g : Best w r) : p=r := by
 have t:=anchor_loss20 hp hr l h g
 by_contra hne
 have y:=mul_pos l (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))
   (by norm_num : (0:ℝ)<400))
 linarith only [y,t]

#print axioms project20
#print axioms robust20
#print axioms anchor_loss20
#print axioms isolated20
end
end LimitPath
