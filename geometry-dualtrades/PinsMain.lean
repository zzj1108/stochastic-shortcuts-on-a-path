import GridMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
structure Five (A B C D E F : Large G) : Prop where
  left : Four A B C D E
  right : Four B C D E F

omit [Fintype V] [Nonempty V] in
theorem Five.rev (s : Five A B C D E F) : Five F E D C B A :=
  ⟨⟨s.right.right.rev,s.right.left.rev⟩,⟨s.left.right.rev,s.left.left.rev⟩⟩

theorem Five.avoid (h : Moore G 57) (s : Five A B C D E F)
    (p : x ∈ add B A ∩ add E F) : x ∉ C.pts := by
  obtain ⟨y,a,b⟩ := s.left.repeatPoint h
  have g := s.left.left
  have o := s.right.right.far h b
  intro c
  simp only [mem_inter,add,mem_sdiff] at p
  have u : x ∈ pin A B C := mem_inter.mpr ⟨p.1.1,mem_sdiff.mpr ⟨c,p.1.2⟩⟩
  have r := card_le_one.mp (le_of_eq (single84 h g.ab g.bc g.ac)) x u y a
  exact o (r ▸ p.2.1)

theorem Five.capacity (h : Moore G 57) (s : Five A B C D E F) :
    2 ≤ (add B A ∩ add E F).card ∧ (add A B ∩ add F E).card ≤ 8 := by
  have g := s.left.left
  have l := s.left.right
  have t := s.right.right
  have r := (profile79 h (((((Reduced.first g.ab).more g.bc g.ac).more g.cd g.bd).more
    l.cd l.bd).more t.cd t.bd)).2.2
  have af : dist A F = 207 := by rw [sym]; omega
  have ae := s.left.len h
  have bf := s.right.len h
  have be := l.len h
  have a := row147 h ((sym B A).trans g.ab) be
  have b := row180 h ((sym B A).trans g.ab) bf
  have c := row147 h t.cd ((sym E B).trans be)
  have f := (sym F B).trans bf
  have u := balance82 A B E F
  have v := balance82 B A E F
  have z := cap85 A B E F
  obtain ⟨i,p,q⟩ := s.left.repeatPoint h
  have o := t.far h q
  have pos : 0 < (add B A ∩ add F E).card := by
    apply card_pos.mpr
    refine ⟨i,?_⟩
    simp only [pin,add,mem_inter,mem_sdiff] at p q ⊢
    tauto
  omega

theorem noFive86 (h : Moore G 57) (s : Five A B C D E F) : False := by
  have low (i : V) (p : i ∈ add B A ∩ add E F) :
      5 ≤ (G.N i ∩ (add A B ∩ add F E)).card := by
    have c := s.avoid h p
    have d := s.rev.avoid h (show i ∈ add E F ∩ add B A by rw [inter_comm]; exact p)
    simp only [mem_inter,add,mem_sdiff] at p
    rw [←overlap83 p.1.1 p.2.1 B E]
    have a := loss83 h (trace83 B i) s.left.left.bc p.1.2 c
    have b := loss83 h (trace83 B i) s.left.left.cd c d
    have e := loss83 h (trace83 B i) s.left.right.cd d p.2.2
    rw [inter_self,show (trace83 B i).card=8 from h.coclique400 B.ind B.sz i p.1.2] at a
    omega
  obtain ⟨num,cap⟩ := s.capacity h
  obtain ⟨i,p,j,q,ne⟩ := one_lt_card.mp num
  have a := low i p
  have b := low j q
  have l := collision83 h (add A B ∩ add F E) ne
  omega

theorem fourSteps86 (h : Moore G 57) {n : ℕ} (w : Reduced R n S T) : n ≤ 4 := by
  have top := (forest79 h w).1
  by_contra! bad
  have eq : n = 5 := by omega
  subst n
  cases w with
  | more w e5 n5 =>
    cases w with
    | more w e4 n4 =>
      cases w with
      | more w e3 n3 =>
        cases w with
        | more w e2 n2 =>
          cases w with
          | more w _ _ => cases w
          | first e1 =>
            exact noFive86 h ⟨⟨⟨e1,e2,e3,n2,n3⟩,⟨e2,e3,e4,n3,n4⟩⟩,
              ⟨⟨e2,e3,e4,n3,n4⟩,⟨e3,e4,e5,n4,n5⟩⟩⟩
#print axioms Five.avoid
#print axioms Five.capacity
#print axioms noFive86
#print axioms fourSteps86
end Shortcuts.Horizon.Trade
