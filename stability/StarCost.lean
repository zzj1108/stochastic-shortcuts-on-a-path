import Chain
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a x y z p : ℝ}

def triple (a x y z : ℝ) : Trio := fun i=> (a, if i=0 then x else if i=1 then y else z)
@[simp] theorem triple0 (a x y z : ℝ) : triple a x y z 0=(a,x) := rfl
@[simp] theorem triple1 (a x y z : ℝ) : triple a x y z 1=(a,y) := rfl
@[simp] theorem triple2 (a x y z : ℝ) : triple a x y z 2=(a,z) := rfl

theorem same_open {u v : Trio} {s t : Labels}
    (g : ∀ i∈s,∃ j∈t,u i=v j) (l : ∀ j∈t,∃ i∈s,v j=u i) : score u s=score v t := by
  have f {u v : Trio} {s t : Labels} (h : ∀ i∈s,∃ j∈t,u i=v j) (x y : ℝ) :
      metric v 0 t x y ≤ metric u 0 s x y := by
    apply maximal u s (good v t le_rfl) (direct v 0 t)
    intro i hi
    obtain ⟨j,hj,m⟩:=h i hi
    rw [m];exact uses v le_rfl t j hj
  exact congrArg area (funext fun x=>funext fun y=>le_antisymm (f l x y) (f g x y))

theorem all_back (u : Trio) : U u=score u [2,1,0] := by
  apply same_open <;> intro i hi <;> refine ⟨i,?_,rfl⟩ <;> simp at hi ⊢ <;> tauto

theorem one_pseudo (a b : ℝ) : Pseudo (onlyEdge (a,b)) := inserted initial le_rfl _ _
theorem two_pseudo (a x y : ℝ) : Pseudo (two (a,x) (a,y)) := inserted (one_pseudo a x) le_rfl _ _

theorem step_two (a x y : ℝ) : two (a,x) (a,y)=ins (onlyEdge (a,x)) 0 x y :=
  change_hub (one_pseudo a x) (toll initial a x 0) y

def part (a b : ℝ) : ℝ := -gain (b-a)+(b-a)*(a+b-1)^2/2

theorem part_cost (h : 0≤a) (k : a≤x) (l : x≤1) : single (a,x)=area base+part a x := by
  rw [single_formula h k l];unfold part;ring

theorem open_pair {u : Trio} {i j : Fin 3} (hi : u i=(a,x)) (hj : u j=(a,y))
    (a0 : 0≤a) (ax : a≤x) (xy : x≤y) (y1 : y≤1) :
    score u [i,j]=area base+part a x+part x y := by
  change area (two (u j) (u i))=_
  rw [hi,hj,show two (a,y) (a,x)=two (a,x) (a,y) from funext fun s=>funext (two_symm _ _ s),
    step_two,join_area (one_pseudo a x) (edge_reg _) (solo_tail ax) xy]
  change single (a,x)+single (x,y)-area base=_
  rw [part_cost a0 ax (xy.trans y1),part_cost (a0.trans ax) xy y1];ring

theorem open_triple (a0 : 0≤a) (ax : a≤x) (xy : x≤y) (yz : y≤z) (z1 : z≤1) :
    U (triple a x y z)=area base+part a x+part x y+part y z := by
  have h : TailFree (two (a,x) (a,y)) y := by
    rw [step_two];exact tail_next (one_pseudo _ _) (solo_tail ax) xy
  rw [all_back]
  change area (ins (two (a,x) (a,y)) 0 a z)=_
  rw [change_hub (two_pseudo a x y) (show two (a,x) (a,y) a y≤0 from toll (one_pseudo a x) a y 0) z,
    join_area (two_pseudo _ _ _) (two_reg _ _) h yz,step_two,
    join_area (one_pseudo a x) (edge_reg _) (solo_tail ax) xy]
  change single (a,x)+single (x,y)-area base+single (y,z)-area base=_
  rw [part_cost a0 ax (xy.trans (yz.trans z1)),part_cost (a0.trans ax) xy (yz.trans z1),
    part_cost ((a0.trans ax).trans xy) yz z1];ring

def orderedCost (p a x y z : ℝ) :=
  part a x+(1-p)*part a y+(1-p)^2*part a z+
    p*part x y+p*(1-p)*part x z+p*part y z

def Interior (a x y z : ℝ) := 0<a ∧ a<x ∧ x<y ∧ y<z ∧ z<1

theorem closed_form (o : Interior a x y z) (p : ℝ) :
    energy (triple a x y z) p = area base+p*orderedCost p a x y z := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  have h0:=ha.le
  have hl:=hx.le
  have m:=hy.le
  have r:=hz.le
  have t:=ht.le
  have h:=expansion (triple a x y z) p
  unfold S T at h
  rw [triple0,triple1,triple2,
    part_cost h0 hl (m.trans (r.trans t)),part_cost h0 (hl.trans m) (r.trans t),
    part_cost h0 ((hl.trans m).trans r) t,
    open_pair (triple0 ..) (triple1 ..) h0 hl m (r.trans t),
    open_pair (triple0 ..) (triple2 ..) h0 hl (m.trans r) t,
    open_pair (triple1 ..) (triple2 ..) h0 (hl.trans m) r t,
    open_triple h0 hl m r t] at h
  unfold refCost at h
  unfold orderedCost
  linarith only [h]

theorem triple_mem (o : Interior a x y z) : triple a x y z∈box 3 := by
  obtain ⟨ha,hx,hy,hz,ht⟩:=o
  apply mem_of_valid
  intro i
  have w : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases w with rfl|rfl|rfl <;> simp only [triple0,triple1,triple2,valid] <;>
    exact ⟨by linarith,by linarith,by linarith⟩

theorem star_min (hp : 0<p) (o : Interior a x y z) (h : Best (triple a x y z) p)
    {b u v w : ℝ} (q : Interior b u v w) : orderedCost p a x y z ≤ orderedCost p b u v w := by
  have t:=h.2 _ (triple_mem q)
  rw [closed_form o,closed_form q] at t
  exact le_of_mul_le_mul_left (le_of_add_le_add_left t) hp
#print axioms closed_form
#print axioms star_min
end
end LimitPath
