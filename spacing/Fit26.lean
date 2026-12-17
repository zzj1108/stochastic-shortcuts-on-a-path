import Gap26
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology


def Center26 (h r x y z : ℝ) :=
    (x=first24 h r ∧ y=second24 h r ∧ z=h) ∨
    (x= -h ∧ y= -second24 h r ∧ z= -first24 h r)

def Fit26 (h r d : ℝ) (w : Vec3) := ∃ i j k x y z, Order3 i j k ∧ Center26 h r x y z ∧
    |w i-x|≤d ∧ |w j-y|≤d ∧ |w k-z|≤d

theorem fit26 (g : r≤h) (ne : l≠m) (hd : 0≤d)
    (e : gap26 h r w l m≤d^2) : Fit26 h r d w := by
  obtain ⟨i,j,k,o,a0,b0,c0⟩:=sort_error h w
  have q : w j-w i≤|w l-w m| ∨ w k-w j≤|w l-w m| := by
    have p0:=(le_abs_self (w l-w m))
    have p1:=(neg_le_abs (w l-w m))
    rcases cover3 i j k l o with rfl|rfl|rfl <;>
      rcases cover3 _ _ _ m o with rfl|rfl|rfl <;> first | contradiction | (left;linarith) | (right;linarith)
  have f (x y z : ℝ) (u0 : Center26 h r x y z)
      (k0 : (w i-x)^2+(w j-y)^2+(w k-z)^2≤d^2) : Fit26 h r d w := by
    refine ⟨i,j,k,x,y,z,o,u0,?_⟩
    exact ⟨sq_to_abs hd (by linarith only [k0,sq_nonneg (w j-y),sq_nonneg (w k-z)]),
      sq_to_abs hd (by linarith only [k0,sq_nonneg (w i-x),sq_nonneg (w k-z)]),
      sq_to_abs hd (by linarith only [k0,sq_nonneg (w i-x),sq_nonneg (w j-y)])⟩
  rw [gap26,c0] at e
  rcases q with q0|q0
  · apply f _ _ _ (Or.inl ⟨rfl,rfl,rfl⟩)
    unfold first24 second24
    linarith only [e,mul_le_mul_of_nonneg_left q0 (sub_nonneg.mpr g)]
  · apply f _ _ _ (Or.inr ⟨rfl,rfl,rfl⟩)
    unfold first24 second24
    linarith only [e,mul_le_mul_of_nonneg_left q0 (sub_nonneg.mpr g)]

theorem sum26 (g : Fit26 h r d w) : |w 0+w 1+w 2|≤3*d := by
  obtain ⟨i,j,k,x,y,z,o,c0,l0,m0,n0⟩:=g
  have e : x+y+z=0 := by
    rcases c0 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold first24 second24 <;> ring
  have f : w 0+w 1+w 2=w i+w j+w k := by
    rcases perm3 o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ring
  rw [f,abs_le]
  constructor <;> linarith only [abs_le.mp l0,abs_le.mp m0,abs_le.mp n0,e]

theorem left26 (g : NearLeft u) (l0 : Fit26 h r d (spanV u))
    (m0 : |midV u 0+midV u 1+midV u 2|≤3*d) (i : Fin 3) :
    |(u i).1-A|≤d+100*fees u := by
  have e:=sum26 l0
  simp only [spanV,midV,dt,dz] at m0 e
  rw [abs_le,A]
  constructor <;> linarith only [abs_le.mp m0,abs_le.mp e,abs_le.mp (g 1),abs_le.mp (g 2),
    abs_le.mp (g i),fees_nn u]

#print axioms fit26
#print axioms left26
end
end LimitPath
