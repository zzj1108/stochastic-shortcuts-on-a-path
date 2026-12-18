import HubCost
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p b : ℝ} {u v : Trio} {i j k : Fin 3}

def HasHub (u : Trio) : Prop := ∃ b, ∀ i,(u i).1=b ∨ (u i).2=b
def FormAt (u : Trio) := ∃ (m : Bool) (a x y z : ℝ), Ordered4 a x y z ∧
    (m=false → Represents u a x y z) ∧ ∀ p : ℝ, energy u p=area base+p*starC m p p a x y z

theorem perm_energy (p : ℝ) (h : Order3 i j k) (r : Matching v u i j k) :
    energy u p=energy v p := by
  obtain ⟨x,y,z⟩:=matched h r
  have t:=expansion v p
  rw [x,y,z,← expansion u p] at t
  linarith only [t]

theorem hub_outer (o : u∈box 3) (h : ∀ i,(u i).1=b) : FormAt u := by
  obtain ⟨i,j,k,q,l,m,_⟩:=sort_error 0 (fun n=>(u n).2)
  have r : Matching (triple b (u i).2 (u j).2 (u k).2) u i j k :=
    ⟨Prod.ext (h i).symm rfl,Prod.ext (h j).symm rfl,Prod.ext (h k).symm rfl⟩
  have f:=valid_of_mem o i
  unfold valid at f;rw [h] at f
  have s : Ordered4 b (u i).2 (u j).2 (u k).2:=⟨f.1,f.2.1,l,m,(valid_of_mem o k).2.2⟩
  exact ⟨false,_,_,_,_,s,(fun _=>⟨i,j,k,q,Or.inl r⟩),fun p=>(perm_energy p q r).trans (outer_cost s _)⟩

theorem hub_inner (o : u∈box 3) (h : Order3 i j k) (f : (u i).2=b)
    (g : (u j).1=b) (w : (u k).1=b) (l : (u j).2≤(u k).2) : FormAt u := by
  have r : Matching (fork3 (u i).1 b (u j).2 (u k).2) u i j k :=
    ⟨Prod.ext rfl f.symm,Prod.ext g.symm rfl,Prod.ext w.symm rfl⟩
  have x:=valid_of_mem o i
  have y:=valid_of_mem o j
  unfold valid at x y;rw [f] at x;rw [g] at y
  have s : Ordered4 (u i).1 b (u j).2 (u k).2:=⟨x.1,x.2.1,y.2.1,l,(valid_of_mem o k).2.2⟩
  exact ⟨true,_,_,_,_,s,(by simp),fun p=>(perm_energy p h r).trans (inner_cost s _)⟩

theorem hub_split (o : u∈box 3) (h : Order3 i j k) (f : (u i).2=b)
    (g : (u j).1=b) (w : (u k).1=b) : FormAt u := by
  rcases le_total (u j).2 (u k).2 with l|l
  · exact hub_inner o h f g w l
  · exact hub_inner o ⟨h.2.1,h.1,h.2.2.symm⟩ f w g l

theorem via_flip (f : FormAt (flipped u)) : FormAt u := by
  unfold FormAt at f
  simp only [flip_energy] at f
  obtain ⟨m,a,x,y,z,o,r,g⟩:=f
  refine ⟨m,a,x,y,z,o,?_,g⟩
  intro t
  obtain ⟨i,j,k,l,h|h⟩:=r t
  · exact ⟨i,j,k,l,Or.inr h⟩
  · have w : flipped (flipped u)=u:=by
      funext n
      simp [flipped,flipEdge]
    rw [w] at h
    exact ⟨i,j,k,l,Or.inl h⟩

theorem hub_cases (o : u∈box 3) (h : HasHub u) : FormAt u := by
  obtain ⟨b,q⟩:=h
  have v : flipped u∈box 3 := by
    apply mem_of_valid
    intro n
    obtain ⟨x,y,z⟩:=valid_of_mem o n
    simp only [valid,flipped,flipEdge]
    exact ⟨by linarith,by linarith,by linarith⟩
  have l {n : Fin 3} (e : (u n).1=b) : (flipped u n).2=1-b := congrArg (fun a=>1-a) e
  have r {n : Fin 3} (e : (u n).2=b) : (flipped u n).1=1-b := congrArg (fun a=>1-a) e
  rcases q 0 with a|a <;> rcases q 1 with c|c <;> rcases q 2 with d|d
  · apply hub_outer o (b:=b)
    intro i
    rcases cover3 0 1 2 i (by unfold Order3;decide) with rfl|rfl|rfl <;> assumption
  · exact hub_split o (by unfold Order3;decide) d a c
  · exact hub_split o (by unfold Order3;decide) c a d
  · exact via_flip (hub_split v (by unfold Order3;decide) (l a) (r c) (r d))
  · exact hub_split o (by unfold Order3;decide) a c d
  · exact via_flip (hub_split v (by unfold Order3;decide) (l c) (r a) (r d))
  · exact via_flip (hub_split v (by unfold Order3;decide) (l d) (r a) (r c))
  · apply via_flip
    apply hub_outer v (b:=1-b)
    intro i
    apply r
    rcases cover3 0 1 2 i (by unfold Order3;decide) with rfl|rfl|rfl <;> assumption
#print axioms hub_cases
end
end LimitPath
