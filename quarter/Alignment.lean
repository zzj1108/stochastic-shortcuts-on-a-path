import JointMain
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p r h : ℝ} {u : Trio}

def Narrow (p : ℝ) : Prop := 0<p ∧ p≤1/20000000
def NearLeft (u : Trio) : Prop := ∀ n, |(u n).1-(u 0).1|≤50*fees u

theorem Narrow.small (hp : Narrow p) : SmallP p := ⟨hp.1,by linarith [hp.2]⟩
theorem Narrow.loc (hp : Narrow p) (o : Best u p) : CloseTo u p := by
  have q:=hp.1
  have s : sigma p≤2*p := by
    nlinarith only [mul_le_mul_of_nonneg_right hp.2 (sq_nonneg p),sigma_sq q.le,q,sigma_nonneg p]
  exact ⟨o.1,fun i=>by linarith only [(optimum_axes hp.small o).1 i,s,q,
    mul_le_mul_of_nonneg_right param.2.2.2.2.2 q.le]⟩

theorem flip_fees (u : Trio) : fees (flipped u)=fees u := by
  have f (e g : Edge) : fee (flipEdge e) (flipEdge g)=fee e g := by
    have h (x : Edge) : dt (flipEdge x)=dt x ∧ dz (flipEdge x)= -dz x := by
      simp only [dt,dz,flipEdge];constructor <;> ring
    unfold fee
    rw [reduced,reduced,(h e).1,(h e).2,(h g).1,(h g).2,neg_sub_neg,abs_sub_comm (dz g)]
  unfold fees flipped;rw [f,f,f]

theorem orient (u : Trio) : NearLeft u ∨ NearLeft (flipped u) := by
  rcases min_le_iff.mp (distance_to_side u) with h|h
  · exact Or.inl (fun i=>(spread_zero (fun n=>(u n).1) i).trans h)
  right
  intro i
  rw [flip_fees]
  change |1-(u i).2-(1-(u 0).2)|≤_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact (spread_zero (fun n=>(u n).2) i).trans h

theorem delta_upper {e g : Edge} {d : ℝ} (v : |dt e-dt g|≤d) (w : |dz e-dz g|≤d) :
    delta e g≤d := by
  unfold dt at v
  unfold dz at w
  rw [abs_le] at v w
  unfold delta
  rcases le_total e.1 g.1 with i|i <;> rcases le_total e.2 g.2 with j|j <;>
    simp only [abs_of_nonpos (sub_nonpos.mpr i),abs_of_nonpos (sub_nonpos.mpr j),
      abs_of_nonneg (sub_nonneg.mpr i),abs_of_nonneg (sub_nonneg.mpr j)] <;> linarith

theorem align_arm (g : NearLeft u) (a : 0≤h) (b : 0≤r)
    (t : err h (spanV u)≤r^2) (m : err h (midV u)≤r^2)
    (n : Fin 3) {w : ℝ} (e : |dt (u n)-w|≤r) :
    delta (u n) (arm w)≤3*r+200*fees u := by
  obtain ⟨i,j,k,_,_,_,l,_,s⟩:=err_fit _ b t
  have f:=abs_le.mp (err_sup _ a b m i)
  have d:=abs_le.mp (err_sup _ a b m k)
  apply delta_upper
  · rw [arm_dt];linarith only [e,b,fees_nn u]
  rw [arm_dz,abs_le]
  have q:=abs_le.mp (g n)
  have y:=abs_le.mp (g i)
  have z:=abs_le.mp (g k)
  simp only [abs_le,spanV,midV,dt,dz] at e l s f d ⊢
  constructor <;> linarith only [f,d,q,y,z,e,l,s]
#print axioms orient
#print axioms align_arm
end
end LimitPath
