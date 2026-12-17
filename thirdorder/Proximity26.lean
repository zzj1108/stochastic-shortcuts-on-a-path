import Wings26
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology


def Opt26 (u : Trio) (p r : ℝ) := BestCap24 u p r ∨ (r=V*p ∧ Best u p)

theorem scale26 (hp : Tiny p) (z : 0≤r) (g : r≤V*p) (o : Opt26 u p r) :
    ∃ d, 0≤d ∧ d≤p/10000 ∧ p*d^2=4*loss26 u p r ∧ 200*fees u≤d ∧
      Fit26 (V*p) r d (spanV u) ∧ |midV u 0+midV u 1+midV u 2|≤3*d := by
  have b : loss26 u p r≤8000000*p^4 ∧
      ∃ i j, i≠j ∧ p/4*(gap26 (V*p) r (spanV u) i j +gap26 (V*p) r (midV u) i j)+
        p^2/2*fees u≤loss26 u p r := by
    rcases o with o|⟨rfl,o⟩
    · obtain ⟨l0,h0⟩:=small_loss26 hp.small z o
      obtain ⟨i,j,ne,l,m⟩:=near_pair24 o.1.2 (spaced24 hp.small h0 g)
      exact ⟨l0,i,j,ne,strong26 hp.1.le z g ne l m⟩
    · have e0 : loss26 u p (V*p)=excess u p:=by simp [loss26,price24]
      rw [e0]
      refine ⟨(optimized hp.small o).2,0,1,by decide,?_⟩
      simp only [gap26,sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_div,zero_mul,sub_zero,decompose]
      linarith only [mul_le_mul_of_nonneg_right param.1 (mul_nonneg hp.1.le (err_nn (V*p) (spanV u))),
        mul_le_mul_of_nonneg_right param.2.2.1 (mul_nonneg hp.1.le (err_nn (V*p) (midV u))),
        mul_nonneg (sq_nonneg p) (fees_nn u)]
  obtain ⟨l0,i,j,ne,t⟩:=b
  have f (w : Vec3) : 0≤gap26 (V*p) r w i j:=by
    unfold gap26
    linarith only [pair_err24 w g ne]
  have q:=hp.1
  have f1:=mul_nonneg q.le (f (spanV u))
  have f2:=mul_nonneg q.le (f (midV u))
  have f3:=mul_nonneg (sq_nonneg p) (fees_nn u)
  have a0 : 0≤loss26 u p r:=by linarith only [t,f1,f2,f3]
  let d:=Real.sqrt (4*loss26 u p r/p)
  have hd : 0≤d:=Real.sqrt_nonneg _
  have e : p*d^2=4*loss26 u p r:=by
    rw [show d^2=4*loss26 u p r/p from Real.sq_sqrt (by positivity)]
    field_simp
  have v0 : d≤p/10000 := by
    have v : d^2≤32000000*p^3:=by
      apply le_of_mul_le_mul_left _ q
      linarith only [e,l0]
    have j0 := hp.sigma_bound
    nlinarith only [hd,v,sigma_sq q.le,sigma_nonneg p,j0,q]
  have k : 200*fees u≤d := by
    apply le_of_mul_le_mul_left _ (pow_pos q 2)
    linarith only [t,f1,f2,e,mul_le_mul_of_nonneg_left v0 (mul_nonneg q.le hd),mul_nonneg (sq_nonneg p) hd]
  refine ⟨d,hd,v0,e,k,fit26 g ne hd ?_,sum26 (fit26 g ne hd ?_)⟩
  · apply le_of_mul_le_mul_left _ q
    linarith only [t,e,f2,f3]
  · apply le_of_mul_le_mul_left _ q
    linarith only [t,e,f1,f3]

theorem turn26 (p r : ℝ) (u : Trio) :
    ∃ v, NearLeft v ∧ energy v p=energy u p ∧ loss26 v p r=loss26 u p r ∧
      fees v=fees u ∧ spanV v=spanV u ∧
      |midV v 0+midV v 1+midV v 2|=|midV u 0+midV u 1+midV u 2| := by
  rcases orient u with l|l
  · exact ⟨u,l,rfl,rfl,rfl,rfl,rfl⟩
  have f : spanV (flipped u)=spanV u:=by
    funext i
    simp only [spanV,dt,flipped,flipEdge];ring
  have m (i : Fin 3) : midV (flipped u) i= -midV u i:=by
    simp only [midV,dz,flipped,flipEdge];ring
  refine ⟨flipped u,l,flip_energy _ _,?_,flip_fees _,f,?_⟩
  · rw [loss26,loss26,decompose,decompose,flip_fees,f]
    have e : err (V*p) (midV (flipped u))=err (V*p) (midV u) := by
      simp only [err,axis,m,neg_sub_neg,neg_sq]
      rw [abs_sub_comm (midV u 1) (midV u 0),abs_sub_comm (midV u 2) (midV u 0),
        abs_sub_comm (midV u 2) (midV u 1)]
    rw [e]
  · rw [m,m,m,←neg_add,←neg_add,abs_neg]

theorem near26 (l0 : Fit26 h r d (spanV u)) (g : NearLeft u)
    (m0 : |midV u 0+midV u 1+midV u 2|≤3*d) (k0 : 200*fees u≤d) :
    ∃ v i j k x y z, Order3 i j k ∧ Center26 h r x y z ∧
      Matching (star26 x y z) v i j k ∧ Steps v u (4*d) := by
  have b (i : Fin 3) (x : ℝ) (q0 : |spanV u i-x|≤d) :
      delta (arm x) (u i)≤4*d := by
    have e:=abs_le.mp (left26 g l0 m0 i)
    have f:=abs_le.mp q0
    have s0 : |A-(u i).1|≤d+100*fees u:=by rw [abs_sub_comm];exact left26 g l0 m0 i
    have a0 : |B+x-(u i).2|≤2*d+100*fees u:=by
      simp only [spanV,dt] at f
      unfold A at e
      rw [B,abs_le]
      constructor <;> linarith only [f,e]
    simp only [delta,arm]
    linarith only [s0,a0,k0]
  obtain ⟨i,j,k,x,y,z,o,c0,t0,t1,t2⟩:=l0
  let v : Trio:=fun n=>if n=i then arm x else if n=j then arm y else arm z
  have s0 : v i=arm x:=by simp [v]
  have s1 : v j=arm y:=by simp [v,o.1.symm]
  have s2 : v k=arm z:=by simp [v,o.2.1.symm,o.2.2.symm]
  refine ⟨v,i,j,k,x,y,z,o,c0,⟨s0.symm,s1.symm,s2.symm⟩,?_⟩
  intro n
  rcases cover3 i j k n o with rfl|rfl|rfl
  · rw [s0];exact b _ _ t0
  · rw [s1];exact b _ _ t1
  · rw [s2];exact b _ _ t2

#print axioms scale26
#print axioms turn26
#print axioms near26
end
end LimitPath
