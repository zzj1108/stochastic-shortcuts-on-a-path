import Orbit
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {u : Trio} {p a x y z : ℝ} {i j k : Fin 3}

structure Canonical (p a x y z : ℝ) : Prop where
  inside : Interior a x y z
  best : Best (triple a x y z) p
  left : |a-A| ≤ width p
  short : |x-(B-V*p)| ≤ width p
  middle : |y-B| ≤ width p
  long : |z-(B+V*p)| ≤ width p

def Represents (u : Trio) (a x y z : ℝ) :=
  ∃ i j k, Order3 i j k ∧
    (Matching (triple a x y z) u i j k ∨ Matching (triple a x y z) (flipped u) i j k)

theorem Represents.transfer (r : Represents u a x y z) (t : Interior a x y z) (o : Best u p) :
    Best (triple a x y z) p := by
  obtain ⟨i,j,k,h,m|m⟩:=r
  · exact matched_best o h m (triple_mem t)
  · exact matched_best (flip_best o) h m (triple_mem t)

theorem Tiny.width_le (hp : Tiny p) : width p ≤ p/100 := by
  unfold width slack
  linarith only [hp.sigma_bound,mul_le_mul_of_nonneg_right hp.2 hp.1.le,hp.1]

theorem Tiny.offset (hp : Tiny p) : p/3 ≤ V*p ∧ V*p ≤ p := by
  have t : 1/3≤V := by unfold V;linarith [tau_bounds]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right t hp.1.le],
    mul_le_of_le_one_left hp.1.le param.2.2.2.2.2⟩

theorem strict_gaps (hp : Tiny p) (l : |a-A|≤width p) (s : |x-(B-V*p)|≤width p)
    (m : |y-B|≤width p) (r : |z-(B+V*p)|≤width p) :
    Interior a x y z ∧ 3/4<x ∧ z<4/5 := by
  have c:=hp.offset
  have g:=hp.width_le
  have h:=hp.1
  have d:=hp.2
  have b:=basic
  have w : B ≤ 159/200 := by unfold B τ; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
  rw [abs_le] at l s m r
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> linarith

theorem canonical_left (hp : Tiny p) (o : Best u p) (h : Order3 i j k)
    (l : NearPoint (u i) A (B-V*p) (width p)) (m : NearPoint (u j) A B (width p))
    (r : NearPoint (u k) A (B+V*p) (width p)) :
    ∃ a x y z, Matching (triple a x y z) u i j k ∧ Canonical p a x y z := by
  have t:=(strict_gaps hp m.1 l.2 m.2 r.2).1
  have c : ∀ n, (u n).1=(u 0).1 := by
    rcases exact_hub hp o with w|w
    · exact w
    · have d : (u i).2=(u j).2 := (w i).trans (w j).symm
      exact False.elim (t.2.2.1.ne d)
  have f : Matching (triple (u j).1 (u i).2 (u j).2 (u k).2) u i j k :=
    ⟨Prod.ext ((c j).trans (c i).symm) rfl,Prod.ext rfl rfl,Prod.ext ((c j).trans (c k).symm) rfl⟩
  exact ⟨_,_,_,_,f,t,matched_best o h f (triple_mem t),m.1,l.2,m.2,r.2⟩

theorem turn_point {e : Edge} {r s : ℝ} (w : NearPoint e (A-s) B r) :
    NearPoint (flipEdge e) A (B+s) r := by
  have h:=basic
  unfold NearPoint flipEdge
  simp only [abs_le]
  exact ⟨⟨by linarith [abs_le.mp w.2],by linarith [abs_le.mp w.2]⟩,
    ⟨by linarith [abs_le.mp w.1],by linarith [abs_le.mp w.1]⟩⟩

theorem normalize_triple (hp : Tiny p) (o : Best u p) :
    ∃ a x y z, Represents u a x y z ∧ Canonical p a x y z := by
  obtain ⟨i,j,k,h,_,_,m,⟨l,r⟩|⟨l,r⟩⟩:=endpoint_profile hp.small o
  · obtain ⟨a,x,y,z,t,g⟩:=canonical_left hp o h l m r
    exact ⟨a,x,y,z,⟨i,j,k,h,Or.inl t⟩,g⟩
  · have l' : NearPoint (flipped u i) A (B-V*p) (width p) := by
      rw [sub_eq_add_neg];apply turn_point;simpa using l
    have m' : NearPoint (flipped u j) A B (width p) := by
      simpa [flipped] using turn_point (s:=0) (e:=u j) (r:=width p) (by simpa using m)
    obtain ⟨a,x,y,z,t,g⟩:=canonical_left hp (flip_best o) h l' m' (turn_point r)
    exact ⟨a,x,y,z,⟨i,j,k,h,Or.inr t⟩,g⟩
#print axioms normalize_triple
#print axioms Represents.transfer
end
end LimitPath
