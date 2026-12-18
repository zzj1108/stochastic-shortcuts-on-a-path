import Spans17
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
variable {w : Trio} {i j k : Fin 3}

theorem S_sum17 (o : Order3 i j k) (w : Trio) :
    S w=single (w i)+single (w j)+single (w k) := by
  unfold S
  rcases perm3 o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> ring

theorem lastLeg17 (ne : i≠j) : ∃ k, Order3 i j k := by
  have u : Order3 i j 0 ∨ Order3 i j 1 ∨ Order3 i j 2:=by unfold Order3;omega
  rcases u with z|z|z
  · exact ⟨0,z⟩
  · exact ⟨1,z⟩
  · exact ⟨2,z⟩

theorem one_s17 (e : area base=1/3) (v : w∈box 3) (i : Fin 3) :
    single (w i)+2*(19526/10^5)≤S w := by
  have z : ∃ j : Fin 3, i≠j:=by
    by_cases h : i=0
    · exact ⟨1,by omega⟩
    · exact ⟨0,h⟩
  obtain ⟨j,n⟩:=z
  obtain ⟨k,t⟩:=lastLeg17 n
  rw [S_sum17 t w]
  linarith only [one_num17 e (valid_of_mem v j),one_num17 e (valid_of_mem v k)]

theorem spans17 (e : area base=1/3) (v : w∈box 3) (i j : Fin 3) :
    67014/10^5-2427/10^4*max 0 ((w i).2-(w j).1)≤S w ∧
    ((w i).2-(w j).1≤19/100 → 6281/10^4≤S w) := by
  by_cases g : i=j
  · subst j
    have q:=one_s17 e v i
    obtain ⟨a,b⟩:=own_floor17 e (a:=(w i).1) (b:=(w i).2) (valid_of_mem v i)
    simp only [Prod.mk.eta] at a b
    constructor
    · linarith only [q,a]
    · intro z;linarith only [q,b z]
  obtain ⟨k,t⟩:=lastLeg17 g
  rw [S_sum17 t w]
  obtain ⟨a,b⟩:=split_floor17 e (a:=(w i).1) (b:=(w i).2) (c:=(w j).1) (d:=(w j).2)
    (valid_of_mem v i) (valid_of_mem v j)
  simp only [Prod.mk.eta] at a b
  have q:=one_num17 e (valid_of_mem v k)
  constructor
  · linarith only [q,a]
  · intro z;linarith only [q,b z]

theorem pin17 (e : area base=1/3) (v : w∈box 3) (g : S w<62772/10^5) (i j : Fin 3) :
    (w i).1<499/1000 ∧ 501/1000<(w i).2 ∧ 19/100<(w i).2-(w j).1 := by
  have u : single (w i)<2372/10^4:=by linarith only [g,one_s17 e v i]
  have q:=through17 e (a:=(w i).1) (b:=(w i).2) (valid_of_mem v i) u
  refine ⟨q.1,q.2,lt_of_not_ge (fun h=>?_)⟩
  linarith only [g,(spans17 e v i j).2 h]

#print axioms spans17
#print axioms pin17
end
end LimitPath
