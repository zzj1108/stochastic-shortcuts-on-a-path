import Fit26
import Class25
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology


def star26 (x y z : ℝ) := triple A (B+x) (B+y) (B+z)
def trialA26 (h r : ℝ) := star26 (first24 h r) (second24 h r) h
def trialB26 (h r : ℝ) := star26 (-h) (-second24 h r) (-first24 h r)

theorem coords26 (z0 : 0≤r) (g : r≤h) (w0 : Center26 h r x y z) :
    -h≤x ∧ x≤y ∧ y≤z ∧ z≤h ∧ (y-x=r ∨ z-y=r) ∧ axis h x y z=(h-r)^2/2 := by
  have b : -h≤x ∧ x≤y ∧ y≤z ∧ z≤h ∧ (y-x=r ∨ z-y=r) := by
    rcases w0 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · unfold first24 second24
      exact ⟨by linarith,by linarith,by linarith,le_rfl,Or.inl (by ring)⟩
    · unfold first24 second24
      exact ⟨le_rfl,by linarith,by linarith,by linarith,Or.inr (by ring)⟩
  refine ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2,?_⟩
  rw [sorted_axis h b.2.1 b.2.2.1]
  rcases w0 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> unfold first24 second24 <;> ring

theorem close26 (hp : SmallP p) (z0 : 0≤r) (g : r≤V*p) (w0 : Center26 (V*p) r x y z)
    (o : Order3 i j k) (f : Matching (star26 x y z) v i j k) :
    (∀ n, radius (v n)≤p) ∧ CloseTo v p ∧ excess v p=price24 p r := by
  obtain ⟨l0,m0,n0⟩:=f
  change arm x=v i at l0
  change arm y=v j at m0
  change arm z=v k at n0
  obtain ⟨a0,b0,c0,e0,_,t0⟩:=coords26 z0 g w0
  have h0 := mul_le_of_le_one_left hp.1.le param.2.2.2.2.2
  have l (n : Fin 3) : radius (v n)≤p := by
    rcases cover3 i j k n o with rfl|rfl|rfl <;>
      simp only [←l0,←m0,←n0,rad_eq,arm_dt,arm_dz,max_self,abs_le] <;> constructor <;> linarith
  have m (n : Fin 3) : (v n).1=A := by
    rcases cover3 i j k n o with rfl|rfl|rfl <;> simp only [← l0,← m0,← n0,arm]
  have q : Common v:=Or.inl fun n=>(m n).trans (m 0).symm
  refine ⟨l,close_mem hp (fun n=>by linarith [l n,hp.1]),?_⟩
  rw [decompose,common_fees q,axis_perm _ _ o,axis_perm _ _ o]
  simp only [spanV,midV,←l0,←m0,←n0,arm_dt,arm_dz,t0,price24,max_eq_right (sub_nonneg.mpr g)]
  ring

theorem feasible26 (hp : SmallP p) (z0 : 0≤r) (g : r≤V*p) (w0 : Center26 (V*p) r x y z) :
    star26 x y z∈Cap24 r := by
  obtain ⟨_,b0,c0,_,d0,_⟩:=coords26 z0 g w0
  have f : Matching (star26 x y z) (star26 x y z) 0 1 2:=⟨rfl,rfl,rfl⟩
  have m0:=(close26 hp z0 g w0 (by unfold Order3;decide) f).2.1.1
  have l0 : A≤B+x:=(valid_of_mem m0 0).2.1
  refine ⟨m0,?_⟩
  rcases d0 with d|d
  · apply slabs24 (a:=A) (b:=B+x) (c:=B+z) l0 (by linarith)
    rintro _ ⟨i,rfl|rfl⟩
    · exact Or.inl ⟨le_rfl,le_add_of_nonneg_right z0⟩
    · have l : i=0 ∨ i=1 ∨ i=2:=by omega
      rcases l with rfl|rfl|rfl <;> simp only [star26,triple0,triple1,triple2,Slab23] <;>
        first | (right;left;constructor <;> linarith) | (right;right;constructor <;> linarith)
  · apply slabs24 (a:=A) (b:=B+x) (c:=B+y) l0 (by linarith)
    rintro _ ⟨i,rfl|rfl⟩
    · exact Or.inl ⟨le_rfl,le_add_of_nonneg_right z0⟩
    · have l : i=0 ∨ i=1 ∨ i=2:=by omega
      rcases l with rfl|rfl|rfl <;> simp only [star26,triple0,triple1,triple2,Slab23] <;>
        first | (right;left;constructor <;> linarith) | (right;right;constructor <;> linarith)

#print axioms feasible26
#print axioms close26
end
end LimitPath
