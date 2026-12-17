import Select30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p a x y z : ℝ}

theorem test_pos30 (hp : Range30 p) (h : Region30 a x y z) :
    0<test29 (1-p) a x y z := by
  obtain ⟨a0,a1,x0,w,y0,y1,z0,z1⟩:=h
  have b : 3/4 ≤ 1-p := by linarith [hp.2]
  have c:=mul_le_mul_of_nonneg_right b (show 0≤x-a by linarith)
  have d:=mul_le_mul_of_nonneg_right b (show 0≤x+y-1 by linarith)
  unfold test29 slope29
  linarith [hp.1]

theorem gap_order30 (hp : Range30 p) (h : Region30 a x y z) (j : y<z) (c : Critical p a x y z) :
    z-y<y-x := by
  have i:=test_pos30 hp h
  obtain ⟨a0,a1,x0,w,y0,y1,z0,z1⟩:=h
  obtain ⟨_,u,v,k⟩:=c
  by_contra! b
  have pp:=hp.1
  have q : 0<1-p := by linarith [hp.2]
  have l:=sub_pos.mpr w
  have r:=sub_pos.mpr j
  have t:=sub_nonneg.mpr b
  have f : 0<slope29 a y z := by unfold slope29;linarith
  have g : 0<1-3*((y-x)+(z-y))/4 := by linarith
  have d : 0<x-a := by linarith
  have e : 0<x+z-1 := by linarith
  have a2 : 0 < (1-p)*gx p a x y z - (1+(1-p)^2)*gy p a x y z + (1-p)*gz p a x y z := by
    rw [weighted_identity29]
    positivity
  rw [u,v,k] at a2
  linarith only [a2]

theorem all_gaps30 (hp : Range30 p) :
    0<high30 p-mid30 p ∧ high30 p-mid30 p<mid30 p-low30 p ∧
    mid30 p-low30 p<low30 p-hub30 p := by
  obtain ⟨_,a,b,_,_,c,_,_⟩:=region30 hp
  exact ⟨sub_pos.mpr (interior30 hp).2.2.2.1,
    gap_order30 hp (region30 hp) (interior30 hp).2.2.2.1 (critical30 hp),by linarith⟩

variable {r : ℝ} {u : Trio}

def spacing30 (p : ℝ) := high30 p-mid30 p

theorem gap_exact30 (hp : Range30 p) (v : Represents u (hub30 p) (low30 p) (mid30 p) (high30 p)) :
    Four23 u r ↔ r<spacing30 p := by
  obtain ⟨_,l,m,n,_⟩:=interior30 hp
  obtain ⟨a,b,c⟩:=all_gaps30 hp
  unfold spacing30
  constructor
  · intro g
    by_contra! h
    have s : ¬Four23 (layout30 p) r := by
      have d : 0≤r := by linarith
      apply slabs24 l.le m.le
      rintro _ ⟨i,rfl|rfl⟩
      · exact Or.inl ⟨le_rfl,le_add_of_nonneg_right d⟩
      · have f : i=0 ∨ i=1 ∨ i=2:=by omega
        rcases f with rfl|rfl|rfl <;> simp only [layout30,triple0,triple1,triple2,Slab23] <;>
          first | (right;left;constructor <;> linarith) | (right;right;constructor <;> linarith)
    apply s
    obtain ⟨i,j,k,d,t|t⟩:=v
    · exact match_four28 d t g
    · exact match_four28 d t (turn_four28 g)
  · intro w
    exact lift26 v (by linarith) (by linarith) (by linarith)

#print axioms all_gaps30
#print axioms gap_exact30
end
end LimitPath
