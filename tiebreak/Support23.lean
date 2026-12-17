import Limits17
import Split23
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}

def Site23 (a b c x : ℝ) : Prop := x=a ∨ x=b ∨ x=c
def Three23 (u : Trio) : Prop :=
  ∃ a b c : ℝ, 0≤a ∧ a≤b ∧ b≤c ∧ c≤1 ∧
    ∀ i, Site23 a b c (u i).1 ∧ Site23 a b c (u i).2

theorem floor23 (e : area base=1/3) (h : Three23 u) : 14155/10^5≤U u := by
  obtain ⟨a,b,c,l,m,n,r,f⟩:=h
  let w:=triple a b c c
  let d:=metric w 0 [0,1]
  have g : Pseudo d:=good w _ le_rfl
  have z (x : ℝ) (s : Site23 a b c x) : d a x≤0 := by
    rcases s with rfl|rfl|rfl
    · exact (g.zero _).le
    · exact uses w le_rfl [0,1] 0 (by simp)
    · exact uses w le_rfl [0,1] 1 (by simp)
  have t (x y : ℝ) : d x y≤metric u 0 [0,1,2] x y := by
    apply maximal u _ g (direct w 0 [0,1])
    intro i _
    refine (g.tri _ a _).trans ?_
    rw [g.sym _ a]
    exact add_nonpos (z _ (f i).1) (z _ (f i).2)
  have k : score w [0,1]≤U u := by
    simpa only [add_zero] using area_le (regular w [0,1] le_rfl) (regular u [0,1,2] le_rfl)
      (c:=0) (fun x y=>by rw [add_zero];exact t x y)
  rw [spoke23 e (u:=w) (triple0 ..) (triple1 ..) l m n r] at k
  have d0 : low17≤F23 a b c:=three17 l r (m.trans n)
  linarith only [low_num17,d0,k]

theorem pair_drop23 (u : Trio) (i j : Fin 3) : U u≤score u [i,j] := by
  apply drop23 (v:=u)
  intro k _
  exact ⟨k,by simp;omega,rfl⟩

theorem total23 (u : Trio) : 3*U u≤T u := by
  unfold T
  linarith only [pair_drop23 u 0 1,pair_drop23 u 0 2,pair_drop23 u 1 2]

def Twin23 (u : Trio) : Prop :=
  ∃ a x y : ℝ, 0≤a ∧ a≤x ∧ x≤1 ∧ a≤y ∧ y≤1 ∧
    ∀ p, energy (triple a x x y) p=energy u p

theorem twin_rep23 (h : u∈box 3) (i j k : Fin 3) (o : Order3 i j k) (d : u i=u j)
    (f : (u i).1=(u k).1) : Twin23 u := by
  obtain ⟨l,g,w⟩:=valid_of_mem h i
  obtain ⟨_,m,n⟩:=valid_of_mem h k
  rw [← f] at m
  refine ⟨_,_,_,l,g,w,m,n,?_⟩
  have t : Matching (triple (u i).1 (u i).2 (u i).2 (u k).2) u i j k := by
    refine ⟨rfl,d,?_⟩
    rw [triple2,f]
  obtain ⟨r,s,b⟩:=matched o t
  intro p
  have e:=expansion (triple (u i).1 (u i).2 (u i).2 (u k).2) p
  rw [r,s,b,← expansion u p] at e
  linarith only [e]

theorem twin_choice23 (h : u∈box 3) (g : ∀ i, (u i).1=a)
    (t : ∀ i, (u i).2=x ∨ (u i).2=y) : Twin23 u := by
  have f (i j : Fin 3) : (u i).1=(u j).1:= (g i).trans (g j).symm
  have d : (u 0).2=(u 1).2 ∨ (u 0).2=(u 2).2 ∨ (u 1).2=(u 2).2 := by
    rcases t 0 with h0|h0 <;> rcases t 1 with h1|h1 <;> rcases t 2 with h2|h2 <;>
      rw [h0,h1,h2] <;> simp
  rcases d with s|s|s
  · exact twin_rep23 h 0 1 2 (by unfold Order3;decide) (Prod.ext (f 0 1) s) (f 0 2)
  · exact twin_rep23 h 0 2 1 (by unfold Order3;decide) (Prod.ext (f 0 2) s) (f 0 1)
  · exact twin_rep23 h 1 2 0 (by unfold Order3;decide) (Prod.ext (f 1 2) s) (f 1 0)

theorem classify23 (e : area base=1/3) (h : u∈box 3) (t : Three23 u) :
    67014/10^5≤S u ∨ Twin23 u := by
  by_cases g : ∃ i j, (u i).2≤(u j).1
  · obtain ⟨i,j,k⟩:=g
    have d:=(spans17 e h i j).1
    rw [max_eq_left (sub_nonpos.mpr k)] at d
    exact Or.inl (by linarith only [d])
  push_neg at g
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
  right
  by_cases q : ∃ i, (u i).1=b
  · obtain ⟨i,hi⟩:=q
    have z : flipped u∈box 3 := by
      apply mem_of_valid
      intro j
      obtain ⟨s,w,k⟩:=valid_of_mem h j
      simp only [valid,flipped,flipEdge]
      exact ⟨by linarith,by linarith,by linarith⟩
    have t0 : Twin23 (flipped u) := by
      apply twin_choice23 (a:=1-c) (x:=1-a) (y:=1-b) z
      · intro j
        have k : (u j).2=c := (r j).resolve_left (by intro d;linarith [g j i])
        simp only [flipped,flipEdge,k]
      · intro j
        rcases l j with d|d <;> simp [flipped,flipEdge,d]
    unfold Twin23 at t0
    simp only [flip_energy] at t0
    exact t0
  · push_neg at q
    exact twin_choice23 h (fun i=>(l i).resolve_right (q i)) r

#print axioms floor23
#print axioms classify23
end
end LimitPath
