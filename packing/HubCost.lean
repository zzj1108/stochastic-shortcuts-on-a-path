import Polar
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a x y z p : ℝ} {u : Trio}
theorem outer_cost (o : Ordered4 a x y z) (p : ℝ) :
    energy (triple a x y z) p=area base+p*starC false p p a x y z := by
  obtain ⟨h0,hl,m,r,t⟩:=o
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
  simp only [starC,Bool.false_eq_true,if_false]
  linarith only [h]

def fork3 (a x y z : ℝ) : Trio := fun i=>if i=0 then (a,x) else if i=1 then (x,y) else (x,z)
theorem fork0 (a x y z : ℝ) : fork3 a x y z 0=(a,x) := rfl
theorem fork1 (a x y z : ℝ) : fork3 a x y z 1=(x,y) := rfl
theorem fork2 (a x y z : ℝ) : fork3 a x y z 2=(x,z) := rfl

theorem fork_pair {i j : Fin 3} (f : u i=(a,x)) (g : u j=(x,y))
    (h : 0≤a) (l : a≤x) (k : x≤y) (t : y≤1) :
    score u [i,j]=area base+part a x+part x y := by
  rw [score_swap]
  change area (two (u i) (u j))=_
  rw [f,g]
  change area (ins (onlyEdge (a,x)) 0 x y)=_
  rw [join_area (one_pseudo _ _) (edge_reg _) (solo_tail l) k]
  change single (a,x)+single (x,y)-area base=_
  rw [part_cost h l (k.trans t),part_cost (h.trans l) k t];ring

theorem fork_all (o : Ordered4 a x y z) :
    U (fork3 a x y z)=area base+part a x+part x y+part y z := by
  obtain ⟨h,l,k,m,t⟩:=o
  rw [all_back]
  change area (ins (ins (onlyEdge (a,x)) 0 x y) 0 x z)=_
  rw [change_hub (inserted (one_pseudo a x) (le_refl (0:ℝ)) x y)
    (toll (one_pseudo _ _) x y 0) z,
    join_area (inserted (one_pseudo _ _) le_rfl x y) (two_reg (a,x) (x,y))
      (tail_next (one_pseudo _ _) (solo_tail l) k) m,
    join_area (one_pseudo _ _) (edge_reg _) (solo_tail l) k]
  change single (a,x)+single (x,y)-area base+single (y,z)-area base=_
  rw [part_cost h l (k.trans (m.trans t)),part_cost (h.trans l) k (m.trans t),
    part_cost ((h.trans l).trans k) m t];ring

theorem inner_cost (o : Ordered4 a x y z) (p : ℝ) :
    energy (fork3 a x y z) p=area base+p*starC true p p a x y z := by
  have b:=fork_all o
  obtain ⟨h,l,k,m,t⟩:=o
  have w:=expansion (fork3 a x y z) p
  unfold S T at w
  rw [fork0,fork1,fork2,part_cost h l (k.trans (m.trans t)),part_cost (h.trans l) k (m.trans t),
    part_cost (h.trans l) (k.trans m) t,fork_pair (fork0 ..) (fork1 ..) h l k (m.trans t),
    fork_pair (fork0 ..) (fork2 ..) h l (k.trans m) t,
    open_pair (fork1 ..) (fork2 ..) (h.trans l) k m t,b] at w
  unfold refCost at w
  simp only [starC,if_true]
  linarith only [w]
#print axioms outer_cost
#print axioms inner_cost
end
end LimitPath
