import Incidence50

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {k m : ℕ}

/-- Extending a leaf by a single edge to a new vertex raises the sum
of squared failed degrees by exactly four. -/
theorem Clean.leaf_increment {A : Finset (V × V)} {a b : V}
    (c : Clean G A) (h : Moore G k) (c' : Clean G (insert (a,b) A))
    (leaf : (ends A a).card = 1) (fresh : (ends A b).card = 0) :
    energy (live G (insert (a,b) A)) k = energy (live G A) k + 4 := by
  have diff : a ≠ b := c'.distinct (mem_insert_self _ _)
  have new : (a,b) ∉ A := by
    intro p
    have : (a,b) ∈ ends A b := mem_filter.mpr ⟨p,.inr rfl⟩
    exact (Nat.ne_of_lt (card_pos.mpr ⟨_,this⟩)) fresh.symm
  have lift (z : V) :
      (ends (insert (a,b) A) z).card ^ 2 =
      (ends A z).card ^ 2 + (if a = z then 3 else 0) + (if b = z then 1 else 0) := by
    have skip : (a,b) ∉ ends A z := fun p => new (mem_filter.mp p).1
    unfold ends at skip leaf fresh ⊢
    rw [filter_insert]
    by_cases ha : a = z
    · subst z
      rw [if_pos (show touches (a,b) a from .inl rfl),card_insert_of_not_mem skip,leaf]
      simp [diff.symm]
    by_cases hb : b = z
    · subst z
      rw [if_pos (show touches (a,b) b from .inr rfl),card_insert_of_not_mem skip,fresh]
      simp [ha]
    simp [touches,ha,hb]
  unfold energy
  simp_rw [c.incidence h,c'.incidence h,lift]
  rw [sum_add_distrib,sum_add_distrib]
  simp [Nat.add_assoc]

/-- A star on m-1 edges, extended at one leaf, attains the non-star bound. -/
theorem Moore.broom_witness [Nonempty V] (h : Moore G k) (lo : 3 ≤ m) (hi : m < k) :
    ∃ F : Finset (V × V), Clean G F ∧ F.card = m ∧ ¬star F ∧
      energy (live G F) k + 2*(m-2) = m*(m+1) := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨S, sub, size⟩ := exists_subset_card_eq (s := G.N x)
    (show m-1 ≤ (G.N x).card by rw [h.deg]; omega)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b, hb, bx⟩ := exists_ne_of_one_lt_card (s := G.N a) (by rw [h.deg]; omega) x
  have ax : a ≠ x := fun e => G.loop _ (e ▸ sub ha)
  have outer : b ∉ S := fun j => h.triangle (sub ha) (sub j) hb
  let edge (y : V) := (x,y)
  let A := S.image edge
  have inA (e : V × V) : e ∈ A ↔ e.1 = x ∧ e.2 ∈ S := by
    constructor
    · intro p
      obtain ⟨y,hy,rfl⟩ := mem_image.mp p
      exact ⟨rfl,hy⟩
    · rintro ⟨j,q⟩
      exact mem_image.mpr ⟨e.2,q,Prod.ext j.symm rfl⟩
  have c : Clean G A := by
    intro e he
    obtain ⟨p,q⟩ := (inA e).mp he
    refine ⟨by rw [p]; exact sub q, ?_⟩
    intro rev
    have z : e.2 = x := ((inA _).mp rev).1
    exact G.loop _ (z ▸ sub q)
  have sz : A.card = m-1 :=
    (card_image_of_injective _ (show Function.Injective edge from
      fun _ _ eq => congrArg Prod.snd eq)).trans size
  let F := insert (a,b) A
  have c' : Clean G F := by
    intro e he
    rcases mem_insert.mp he with rfl | p
    · refine ⟨hb,?_⟩
      change (b,a) ∉ insert (a,b) A
      have ba : b ≠ a := fun z => G.loop _ (z ▸ hb)
      simp [inA,bx,ba]
    · refine ⟨(c e p).1,?_⟩
      intro rev
      rcases mem_insert.mp rev with eq | r
      · have be : e.1 = b := congrArg Prod.snd eq
        exact bx (be.symm.trans ((inA e).mp p).1)
      · exact (c e p).2 r
  have fsz : F.card = m := by
    rw [show F = insert (a,b) A from rfl,card_insert_of_not_mem (by simp [inA,ax]),sz]
    omega
  have leaf : ends A a = {(x,a)} := by
    ext e
    rw [ends,mem_filter,inA,mem_singleton]
    constructor
    · rintro ⟨⟨p,_⟩,q⟩
      exact Prod.ext p (q.resolve_left (fun eq => ax (eq.symm.trans p)))
    · rintro rfl
      exact ⟨⟨rfl,ha⟩,.inr rfl⟩
  have fresh : ends A b = ∅ := by
    ext e
    rw [ends,mem_filter,inA]
    simp only [not_mem_empty,iff_false]
    rintro ⟨⟨p,q⟩,r⟩
    rcases r with eq | eq
    · exact bx (eq.symm.trans p)
    · exact outer (eq ▸ q)
  have first := (c.square h).2.mpr (by
    intro e j f p
    exact .inl (.inl (((inA f).mp p).1.trans ((inA e).mp j).1.symm)))
  have delta := c.leaf_increment h c' (by rw [leaf,card_singleton]) (by rw [fresh,card_empty])
  change energy (live G F) k = _ at delta
  have val : energy (live G F) k + 2*(m-2) = m*(m+1) := by
    rw [delta,first]
    have : A.card + 1 = m := by omega
    have : A.card + 1 = (m-2) + 2 := by omega
    nlinarith
  refine ⟨F,c',fsz,?_,val⟩
  rintro ⟨y,all⟩
  have maxval := (c'.square h).2.mpr (by
    intro e p f q
    rcases all e p with eq | eq
    · exact .inl (eq.symm ▸ all f q)
    · exact .inr (eq.symm ▸ all f q))
  rw [fsz] at maxval
  omega

#print axioms Clean.leaf_increment
#print axioms Moore.broom_witness
end Shortcuts.Horizon
