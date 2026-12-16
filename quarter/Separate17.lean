import Shape17
import Orbit
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
variable {a b c d : ℝ}

theorem slide17 {m : D} (h : TailFree m b) (o : b≤c) : TailFree m c := by
  intro x y hy
  rw [h x y (o.trans hy),h x c o]

theorem separate17 (i : a≤b) (j : b≤c) (k : c≤d) :
    area (two (a,b) (c,d))=single (a,b)+single (c,d)-area base :=
  join_area (one_pseudo a b) (edge_reg (a,b)) (slide17 (solo_tail i) j) k

theorem translate17 (e : area base=1/3) (v : valid (a,b)) (w : valid (c,d))
    (t : b-a=d-c) (q : (c+d-1)^2≤(a+b-1)^2) :
    single (c,d)≤single (a,b) := by
  rw [single_formula v.1 v.2.1 v.2.2,single_formula w.1 w.2.1 w.2.2,e]
  dsimp only
  rw [← t]
  linarith only [mul_le_mul_of_nonneg_left q (sub_nonneg.mpr (show a≤b from v.2.1))]

theorem separate_sum17 (e : area base=1/3) (l : 0≤a) (i : a≤b) (j : b≤c)
    (k : c≤d) (r : d≤1) : low17+1/3 ≤ single (a,b)+single (c,d) := by
  let m:=max b (min c (1/2))
  have u : b≤m:=le_max_left _ _
  have t : m≤c:=max_le j (min_le_left _ _)
  have va : valid (a,b):=⟨l,i,by linarith⟩
  have vb : valid (c,d):=⟨by linarith,k,r⟩
  have vc : valid (m-b+a,m):=by
    simp only [valid];exact ⟨by linarith,by linarith,by linarith⟩
  have vd : valid (m,m-c+d):=by
    simp only [valid];exact ⟨by linarith,by linarith,by linarith⟩
  have h : single (m-b+a,m) ≤ single (a,b) := by
    apply translate17 e va vc (by ring)
    by_cases o : b≤1/2
    · have y : m≤1/2:=max_le o (min_le_right _ _)
      nlinarith only [mul_nonneg (sub_nonneg.mpr u) (show 0≤1-a-m by linarith)]
    · rw [show m=b from max_eq_left ((min_le_right _ _).trans (le_of_not_ge o)),sub_self,zero_add]
  have g : single (m,m-c+d) ≤ single (c,d) := by
    apply translate17 e vb vd (by ring)
    by_cases o : 1/2≤c
    · have y : 1/2≤m:=le_max_of_le_right (le_min o le_rfl)
      nlinarith only [mul_nonneg (sub_nonneg.mpr t) (show 0≤m+d-1 by linarith)]
    · have mc : m=c:=by unfold m;rw [min_eq_left (le_of_not_ge o),max_eq_right j]
      rw [mc,sub_self,zero_add]
  apply le_trans _ (add_le_add h g)
  rw [single17 e vc,single17 e vd]
  have q:=three17 (a:=m-b+a) (b:=m) (c:=m-c+d) (by linarith) (by linarith) (by linarith)
  have id : tails17 m+tails17 (1-m)=1/3:=by unfold tails17;ring
  linarith only [q,id]

#print axioms separate_sum17
end
end LimitPath
