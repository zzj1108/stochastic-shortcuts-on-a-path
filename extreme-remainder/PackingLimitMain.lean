import CrossingsMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
variable {L : Finset (Large G)}
def target99 (C : Large G) (x z : V) : ℕ :=
  1 + 48*(if z ∈ C.pts then 1 else 0) + 7*(if z ∈ G.N x then 1 else 0)
def rem99 (C : Large G) (x : V) (L : Finset (Large G)) (z : V) :=
  target99 C x z - (mult97 L z + 49*(if z=x then 1 else 0))

theorem Family97.le99 (h : Moore G 57) (s : Family97 C x L) (t : L.card=56) (z : V) :
    mult97 L z + 49*(if z=x then 1 else 0) ≤ target99 C x z := by
  unfold target99
  by_cases e : z=x
  · subst z
    have m : mult97 L x = 0 := sum_eq_zero (fun B p => if_neg (s.out B p))
    simp [m,s.mem,G.loop]
  by_cases p : z ∈ C.pts
  · obtain ⟨y,u,v⟩ := h.via e (fun r => C.ind.away p r s.mem)
    have bound (B : Large G) (_ : B ∈ L) :
        (if z ∈ B.pts then 1 else 0) + (if y ∈ B.pts then 1 else 0) ≤ (1:ℕ) := by
      by_cases k : z ∈ B.pts
      · simp [k,B.ind.away k u]
      simp [k]; split <;> omega
    have r := sum_le_sum bound
    rw [sum_add_distrib,sum_const,smul_eq_mul,t] at r
    change mult97 L z + mult97 L y ≤ _ at r
    have g := s.range98 h t v
    rw [if_neg e,if_pos p]
    omega
  by_cases q : z ∈ G.N x
  · simpa [p,q,e] using s.cap h q
  have j : mult97 L z ≤ 1 := by
    unfold mult97
    rw [sum_boole,Nat.cast_id,card_le_one]
    intro B a D b
    obtain ⟨l,m⟩ := mem_filter.mp a
    obtain ⟨u,v⟩ := mem_filter.mp b
    apply Classical.byContradiction
    intro ne
    have f : z ∈ pin B C D := mem_inter.mpr ⟨m,mem_sdiff.mpr ⟨v,p⟩⟩
    rw [←meet97 h (s.tight B l) (s.tight D u) ne s.mem (s.out B l) (s.out D u)] at f
    exact q (mem_inter.mp (mem_inter.mp f).1).1
  simpa [p,q,e] using j

theorem row99 (h : Moore G 57) (C : Large G) (z : V) :
    (G.N z ∩ C.pts).card + 8*(if z ∈ C.pts then 1 else 0) = 8 := by
  by_cases p : z ∈ C.pts
  · rw [if_pos p,C.ind z p]
  rw [if_neg p,h.coclique400 C.ind C.sz z p]

theorem Family97.res99 (h : Moore G 57) (s : Family97 C x L) (t : L.card=56) (z : V) :
    (∑ y ∈ G.N z, rem99 C x L y) + 8*rem99 C x L z = 8 := by
  have eq (y : V) : rem99 C x L y + (mult97 L y + 49*(if y=x then 1 else 0)) =
      target99 C x y := Nat.sub_add_cancel (s.le99 h t y)
  have a := sum_congr (s₁ := G.N z) rfl (fun y _ => eq y)
  have f (P : Finset V) : (G.N z).filter (fun y => y ∈ P) = G.N z ∩ P := by ext; simp
  have g : (G.N z).filter (fun y => y=x) = G.N z ∩ {x} := by ext; simp
  unfold target99 at a
  simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id,f,g,sum_const,smul_eq_mul,h.deg] at a
  have b := sum_congr (s₁ := L) rfl (fun B _ => row99 h B z)
  rw [sum_add_distrib,←mul_sum,←count97,sum_const,smul_eq_mul,t] at b
  change (∑ i ∈ G.N z, mult97 L i) + 8*mult97 L z = _ at b
  have c := row99 h C z
  have d := eq z
  unfold target99 at d
  have u : (G.N z ∩ {x}).card = if z ∈ G.N x then 1 else 0 := by
    have l : x ∈ G.N z ↔ z ∈ G.N x := ⟨fun p => G.sym p,fun p => G.sym p⟩
    by_cases m : x ∈ G.N z
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr m),card_singleton,if_pos (l.mp m)]
    rw [if_neg (mt l.mpr m),card_eq_zero]
    ext i; simp only [mem_inter,mem_singleton,not_mem_empty,iff_false]; rintro ⟨jt,et⟩; exact m (et ▸ jt)
  rw [u] at a
  by_cases e : z=x
  · subst z
    simp only [inter_self,h.deg,if_pos rfl,if_neg (G.loop x)] at a d
    simp only [if_neg (G.loop x),if_pos s.mem] at c
    simp [s.mem] at d
    omega
  have k := h.unique x z (Ne.symm e)
  unfold routes at k
  rw [inter_comm (G.N z) (G.N x)] at a
  rw [if_neg e] at d
  omega

theorem Family97.complete99 (h : Moore G 57) (s : Family97 C x L) (t : L.card=56) :
    ∃ B : Large G, B ∉ L ∧ dist C B = 57 ∧ x ∉ B.pts := by
  let P := univ.filter (fun z => rem99 C x L z = 1)
  have bit (z : V) : rem99 C x L z = if z ∈ P then 1 else 0 := by
    have l := s.res99 h t z
    simp only [P,mem_filter,mem_univ,true_and]
    split <;> omega
  have e (z : V) : hits G P z + 8*(if z ∈ P then 1 else 0) = 8 := by
    have a := s.res99 h t z
    rw [sum_congr rfl (fun y _ => bit y),sum_boole,Nat.cast_id,bit z] at a
    exact a
  have ind : Independent G P := by
    intro z p
    have a := e z
    rw [if_pos p] at a
    change hits G P z = 0
    omega
  have sz : P.card = 400 := by
    have a := sum_congr (s₁ := univ) rfl (fun z _ => e z)
    rw [sum_add_distrib,h.hits_first,←mul_sum,sum_boole,Nat.cast_id,sum_const,
      smul_eq_mul,card_univ,h.order_from_row] at a
    simp at a
    omega
  have eq (z : V) : (if z ∈ P then 1 else 0) + (mult97 L z + 49*(if z=x then 1 else 0)) =
      target99 C x z := by
    rw [←bit z]; exact Nat.sub_add_cancel (s.le99 h t z)
  have o : x ∉ P := by
    have b := eq x
    simp only [target99,if_pos s.mem,if_neg (G.loop x),if_pos rfl] at b
    intro p
    rw [if_pos p] at b
    norm_num at b; omega
  have r : (C.pts ∩ P).card=343 := by
    have a := sum_congr (s₁ := C.pts) rfl (fun z _ => eq z)
    have l (B : Large G) (m : B ∈ L) : (C.pts ∩ B.pts).card=343 := by
      have b := card_sdiff_add_card_inter C.pts B.pts
      rw [C.sz,show (C.pts \ B.pts).card=57 from (sym B C).trans (s.tight B m)] at b
      omega
    have f (Q : Finset V) : C.pts.filter (fun y => y ∈ Q) = C.pts ∩ Q := by ext; simp
    have g : C.pts.filter (fun y => y=x) = {x} := by ext; simp; exact fun e => e.symm ▸ s.mem
    unfold target99 at a
    simp only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id,f,g,card_singleton,inter_self,
      sum_const,smul_eq_mul,C.sz,count97 L C.pts,sum_congr rfl l,t] at a
    rw [inter_comm C.pts (G.N x),C.ind x s.mem] at a
    omega
  let B : Large G := ⟨P,ind,sz⟩
  refine ⟨B,?_,?_,o⟩
  · intro m
    have z := (s.missing98 h t).2 B m
    have l : block97 x B ⊆ hole98 x L := by
      intro y p
      obtain ⟨a,b⟩ := mem_inter.mp p
      have u := eq y
      have j : y ≠ x := fun k => G.loop x (k ▸ a)
      simp only [target99,if_neg (C.ind.away s.mem a),if_pos a,if_neg j,
        if_pos (show y ∈ P from b)] at u
      exact mem_filter.mpr ⟨a,by omega⟩
    rw [inter_eq_left.mpr l,show (block97 x B).card=8 from h.coclique400 ind sz x o] at z
    omega
  · have a := card_sdiff_add_card_inter P C.pts
    rw [sz,inter_comm] at a
    change (P \ C.pts).card = 57
    omega
#print axioms Family97.le99
#print axioms Family97.res99
#print axioms Family97.complete99
end Shortcuts.Horizon.Trade
