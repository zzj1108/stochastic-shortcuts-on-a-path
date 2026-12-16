import MotionMain
set_option autoImplicit false
set_option maxHeartbeats 30000000
namespace LimitPath
noncomputable section

def pinned19 (p a b c d : ℝ) :=
 ∀ i j k l, canonical19 p i j k l → size19 (i-a) (j-b) (k-c) (l-d) ≤ 1/10^15
theorem certify19 {p a b c d : ℝ} (hp : prob16 p) (g : region19 a b c d)
 (c0 : |Row019.pre a b c d p|≤5/10^16)
 (c1 : |Row119.pre a b c d p|≤5/10^16)
 (c2 : |Row219.pre a b c d p|≤5/10^16)
 (c3 : |Row319.pre a b c d p|≤5/10^16)
 : pinned19 p a b c d := by
 intro i j k l hv
 have h:=mid19 g hv.1
 obtain ⟨z0,z1,z2,z3⟩:=sizes19 (i-a) (j-b) (k-c) (l-d)
 have pos:=(abs_nonneg _).trans z0
 have m0 : |i-a|≤5/10^16+size19 (i-a) (j-b) (k-c) (l-d)/5 := by
   have e:=Row019.secant a b c d i j k l p p
   rw [Row019.stationary hv.1 hp hv.2,sub_self,zero_mul] at e
   rw [abs_le]
   constructor <;> linarith only [abs_le.mp c0,e,pos,
     abs_le.mp (absProd19 (Row019.b0 h hp) z0),abs_le.mp (absProd19 (Row019.b1 h hp) z1),abs_le.mp (absProd19 (Row019.b2 h hp) z2),abs_le.mp (absProd19 (Row019.b3 h hp) z3)]
 have m1 : |j-b|≤5/10^16+size19 (i-a) (j-b) (k-c) (l-d)/5 := by
   have e:=Row119.secant a b c d i j k l p p
   rw [Row119.stationary hv.1 hp hv.2,sub_self,zero_mul] at e
   rw [abs_le]
   constructor <;> linarith only [abs_le.mp c1,e,pos,
     abs_le.mp (absProd19 (Row119.b0 h hp) z0),abs_le.mp (absProd19 (Row119.b1 h hp) z1),abs_le.mp (absProd19 (Row119.b2 h hp) z2),abs_le.mp (absProd19 (Row119.b3 h hp) z3)]
 have m2 : |k-c|≤5/10^16+size19 (i-a) (j-b) (k-c) (l-d)/5 := by
   have e:=Row219.secant a b c d i j k l p p
   rw [Row219.stationary hv.1 hp hv.2,sub_self,zero_mul] at e
   rw [abs_le]
   constructor <;> linarith only [abs_le.mp c2,e,pos,
     abs_le.mp (absProd19 (Row219.b0 h hp) z0),abs_le.mp (absProd19 (Row219.b1 h hp) z1),abs_le.mp (absProd19 (Row219.b2 h hp) z2),abs_le.mp (absProd19 (Row219.b3 h hp) z3)]
 have m3 : |l-d|≤5/10^16+size19 (i-a) (j-b) (k-c) (l-d)/5 := by
   have e:=Row319.secant a b c d i j k l p p
   rw [Row319.stationary hv.1 hp hv.2,sub_self,zero_mul] at e
   rw [abs_le]
   constructor <;> linarith only [abs_le.mp c3,e,pos,
     abs_le.mp (absProd19 (Row319.b0 h hp) z0),abs_le.mp (absProd19 (Row319.b1 h hp) z1),abs_le.mp (absProd19 (Row319.b2 h hp) z2),abs_le.mp (absProd19 (Row319.b3 h hp) z3)]
 have m : size19 (i-a) (j-b) (k-c) (l-d) ≤ 5/10^16+size19 (i-a) (j-b) (k-c) (l-d)/5 :=
   max_le (max_le m0 m1) (max_le m2 m3)
 linarith only [m]
#print axioms certify19
end
end LimitPath
