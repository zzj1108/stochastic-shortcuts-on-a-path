import Sector25
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Bool}
open Filter Topology


def Acts25 (v u : Trio) := ∃ i j k, Order3 i j k ∧ Matching v u i j k
def Orbit25 (v u : Trio) := Acts25 v u ∨ Acts25 v (flipped u)

theorem same25 (h0 : Orbit25 v u) (p : ℝ) : energy v p=energy u p := by
  have l (b : Trio) (m : Acts25 v b) : energy v p=energy b p := by
    obtain ⟨i,j,k,o,h1⟩:=m
    obtain ⟨s0,t0,w0⟩:=matched o h1
    have q:=expansion v p
    rw [s0,t0,w0,← expansion b p] at q
    linarith
  rcases h0 with m|m
  · exact l u m
  · rw [l _ m,flip_energy]

theorem rep25 (g : ∀ i, (u i).1=a) (t : ∀ i, (u i).2=x ∨ (u i).2=y) :
    ∃ b c, Acts25 (triple a b b c) u := by
  have f (i j : Fin 3) : (u i).1=(u j).1:= (g i).trans (g j).symm
  have d : (u 0).2=(u 1).2 ∨ (u 0).2=(u 2).2 ∨ (u 1).2=(u 2).2 := by
    rcases t 0 with h0|h0 <;> rcases t 1 with h1|h1 <;> rcases t 2 with h2|h2 <;>
      rw [h0,h1,h2] <;> simp
  have l (i j k : Fin 3) (o : Order3 i j k) (s0 : (u i).2=(u j).2) :
      ∃ b c, Acts25 (triple a b b c) u := by
    refine ⟨(u i).2,(u k).2,i,j,k,o,?_,?_,?_⟩
    · rw [triple0];exact Prod.ext (g i).symm rfl
    · rw [triple1];exact Prod.ext (g j).symm s0
    · rw [triple2];exact Prod.ext (g k).symm rfl
  rcases d with s0|s0|s0
  · exact l 0 1 2 (by unfold Order3;decide) s0
  · exact l 0 2 1 (by unfold Order3;decide) s0
  · exact l 1 2 0 (by unfold Order3;decide) s0

theorem sorted25 (t : Three23 u) (g : ∀ i j, (u j).1<(u i).2) :
    ∃ a b c, Orbit25 (triple a b b c) u := by
  obtain ⟨a,b,c,_,m,n,_,f⟩:=t
  have l (i : Fin 3) : (u i).1=a ∨ (u i).1=b := by
    have v : (u i).2≤c := by rcases (f i).2 with d|d|d <;> linarith
    rcases (f i).1 with d|d|d
    · exact Or.inl d
    · exact Or.inr d
    · linarith [g i i]
  have r (i : Fin 3) : (u i).2=b ∨ (u i).2=c := by
    have v : a≤(u i).1 := by rcases l i with d|d <;> linarith
    rcases (f i).2 with d|d|d
    · linarith [g i i]
    · exact Or.inl d
    · exact Or.inr d
  by_cases q : ∃ i, (u i).1=b
  · obtain ⟨i,hi⟩:=q
    have t0 : ∃ x y, Acts25 (triple (1-c) x x y) (flipped u) := by
      apply rep25 (x:=1-a) (y:=1-b)
      · intro j
        have k : (u j).2=c := (r j).resolve_left (by intro d;linarith [g j i])
        simp only [flipped,flipEdge,k]
      · intro j
        rcases l j with d|d <;> simp [flipped,flipEdge,d]
    obtain ⟨x,y,z⟩:=t0
    exact ⟨_,_,_,Or.inr z⟩
  · push_neg at q
    obtain ⟨x,y,z⟩:=rep25 (fun i=>(l i).resolve_right (q i)) r
    exact ⟨_,_,_,Or.inl z⟩

theorem cap25 (l : valid (a,x)) (m : valid (a,y)) : triple a x x y∈Cap24 0 := by
  have v0:=(star_states23 straight_area l.1 l.2.1 l.2.2 l.2.1 l.2.2 m.2.1 m.2.2).1
  refine ⟨v0,(three_zero24 v0).mp ⟨a,min x y,max x y,l.1,le_min l.2.1 m.2.1,min_le_max,
    max_le l.2.2 m.2.2,?_⟩⟩
  intro i
  have h1 : i=0 ∨ i=1 ∨ i=2:=by omega
  rcases le_total x y with e|e
  · rcases h1 with rfl|rfl|rfl <;> simp [triple,Site23,min_eq_left e,max_eq_right e]
  · rcases h1 with rfl|rfl|rfl <;> simp [triple,Site23,min_eq_right e,max_eq_left e]

theorem normal25 (hp : SmallP p) (h0 : u∈Cap24 0) (b0 : energy u p≤refCost p) :
    ∃ a x y, Orbit25 (layout25 p a x y) u ∧ layout25 p a x y∈Cap24 0 := by
  have l:=cheap_local24 hp h0.1 b0
  have g (i j : Fin 3) : (u j).1<(u i).2 := by
    simpa only [add_zero] using spaced24 hp l (mul_nonneg param.2.2.2.2.1.le hp.1.le) j i
  obtain ⟨a,x,y,m⟩:=sorted25 ((three_zero24 h0.1).mpr h0.2) g
  have f (v : Trio) (h1 : v∈box 3) (k0 : Acts25 (triple a x x y) v) :
      triple a x x y∈Cap24 0 := by
    obtain ⟨i,j,k,_,h2,_,h3⟩:=k0
    rw [triple0] at h2
    rw [triple2] at h3
    exact cap25 (h2.symm ▸ valid_of_mem h1 i) (h3.symm ▸ valid_of_mem h1 k)
  have v0 : triple a x x y∈Cap24 0 := by
    rcases m with b|b
    · exact f _ h0.1 b
    · apply f _ _ b
      apply mem_of_valid
      intro j
      obtain ⟨s0,w0,k0⟩:=valid_of_mem h0.1 j
      simp only [valid,flipped,flipEdge]
      exact ⟨by linarith,by linarith,by linarith⟩
  have l0 (t z : ℝ) : t+p*((z-t)/p)=z:=by field_simp [hp.1.ne']
  refine ⟨(a-A)/p,(x-B)/p,(y-B)/p,?_⟩
  rw [layout25,l0,l0,l0]
  exact ⟨m,v0⟩

#print axioms normal25
end
end LimitPath

