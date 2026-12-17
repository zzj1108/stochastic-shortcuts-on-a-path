import Curves23
import StarCost
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}

variable {i j : Fin 3} {s q : Labels}

theorem drop23 (h : ∀ i∈q, ∃ j∈s, u i=v j) : score v s≤score u q := by
  have f (x y : ℝ) : metric v 0 s x y ≤ metric u 0 q x y := by
    apply maximal u q (good v s le_rfl) (direct v 0 s)
    intro i hi
    obtain ⟨j,hj,m⟩:=h i hi
    rw [m]; exact uses v le_rfl s j hj
  simpa only [add_zero] using area_le (regular v s le_rfl) (regular u q le_rfl) (c:=0)
    (fun x y=>by rw [add_zero];exact f x y)

theorem collapse23 (h : u i=u j) : score u [i,j]=single (u i) := by
  change score u [i,j]=score u [i]
  apply same_open
  · intro k hk
    refine ⟨i,by simp,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl
    · rfl
    · exact h.symm
  · intro k hk
    exact ⟨k,by simp at hk; simp [hk],rfl⟩

theorem U_copy23 (h : u 0=u 1) : U u=score u [0,2] := by
  apply same_open
  · intro k hk
    by_cases d : k=1
    · exact ⟨0,by simp,d.symm ▸ h.symm⟩
    · exact ⟨k,by simp at hk ⊢;tauto,rfl⟩
  · intro k hk
    exact ⟨k,by simp at hk ⊢;tauto,rfl⟩

theorem U_drop23 (u : Trio) : 2*U u≤score u [0,2]+score u [1,2] := by
  have h (i : Fin 3) : U u≤score u [i,2] := by
    apply drop23 (v:=u)
    intro k _
    exact ⟨k,by simp;omega,rfl⟩
  linarith only [h 0,h 1]

theorem spoke23 (e : area base=1/3) (hi : u i=(a,x)) (hj : u j=(a,y))
    (l : 0≤a) (m : a≤x) (n : x≤y) (r : y≤1) : score u [i,j]=F23 a x y := by
  rw [open_pair hi hj l m n r,e]
  unfold F23 tails17 gap17 part gain
  ring

theorem two_spokes23 (e : area base=1/3) (hi : u i=(a,x)) (hj : u j=(a,y))
    (l : 0≤a) (m : a≤x) (n : x≤1) (k : a≤y) (r : y≤1) : score u [i,j]=H23 a x y := by
  unfold H23
  rcases le_total x y with d|d
  · rw [min_eq_left d,max_eq_right d];exact spoke23 e hi hj l m d r
  · have t : score u [i,j]=score u [j,i] := by
      apply same_open <;> intro w hw <;> exact ⟨w,by simp at hw ⊢;tauto,rfl⟩
    rw [min_eq_right d,max_eq_left d,t];exact spoke23 e hj hi l k d n

theorem star_states23 (e : area base=1/3) (l : 0≤a) (m : a≤x) (n : x≤1)
    (k : a≤y) (r : y≤1) (d : a≤z) (b : z≤1) :
    triple a x y z∈box 3 ∧ S (triple a x y z)=J23 a x+J23 a y+J23 a z ∧
    T (triple a x y z)=H23 a x y+H23 a x z+H23 a y z ∧
    2*U (triple a x y z)≤H23 a x z+H23 a y z := by
  let w:=triple a x y z
  have a0:=two_spokes23 e (u:=w) (triple0 ..) (triple1 ..) l m n k r
  have a1:=two_spokes23 e (u:=w) (triple0 ..) (triple2 ..) l m n d b
  have a2:=two_spokes23 e (u:=w) (triple1 ..) (triple2 ..) l k r d b
  refine ⟨mem_of_valid (fun i=>?_),?_,?_,?_⟩
  · change valid (w i)
    have h : i=0 ∨ i=1 ∨ i=2:=by omega
    rcases h with rfl|rfl|rfl
    · exact ⟨l,m,n⟩
    · exact ⟨l,k,r⟩
    · exact ⟨l,d,b⟩
  · unfold S
    rw [triple0,triple1,triple2,single17 e (show valid (a,x) from ⟨l,m,n⟩),
      single17 e (show valid (a,y) from ⟨l,k,r⟩),single17 e (show valid (a,z) from ⟨l,d,b⟩)]
    rfl
  · change score w [0,1]+score w [0,2]+score w [1,2]=_
    rw [a0,a1,a2]
  · rw [← a1,← a2]; exact U_drop23 w

theorem twin_states23 (e : area base=1/3) (l : 0≤a) (m : a≤x) (n : x≤1) (k : a≤y) (r : y≤1) :
    S (triple a x x y)=2*J23 a x+J23 a y ∧ T (triple a x x y)=J23 a x+2*H23 a x y ∧
    U (triple a x x y)=H23 a x y := by
  obtain ⟨_,s0,t0,_⟩:=star_states23 e l m n m n k r
  have f : H23 a x x=J23 a x := by simp [H23,F23,J23,gap17]
  rw [f] at t0
  refine ⟨by linarith only [s0],by linarith only [t0],?_⟩
  rw [U_copy23 (u:=triple a x x y) rfl]
  exact two_spokes23 e (triple0 ..) (triple2 ..) l m n k r

#print axioms collapse23
#print axioms star_states23
#print axioms twin_states23
end
end LimitPath
