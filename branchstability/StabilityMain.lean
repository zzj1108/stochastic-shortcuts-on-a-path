import Tight70
import EnergyMain
import Endpoint70
import Leaves70
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Split
open Matrix Finset
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {b : ℕ}
variable (s : Split G b) {r a : V}

theorem minimum70 (h : Moore G 57) (rt : s.Rooted r) :
    ∃ m : ℕ, 1 ≤ m ∧ 55+2*m ≤ 2*s.pairs r ∧
      (s.active r).card * m ≤ 2*s.pairs r ∧ 56 ≤ m * ((s.active r).card-1) ∧
      (∀ q : ℕ, (57-(s.active r).card)*s.d + (m-1)*((2*q+1)*s.d) ≤
        (m-1)*(s.d*s.d+b*q*(q+1))) := by
  have low := s.ten h rt
  obtain ⟨x,hx,mn⟩ := exists_min_image (s.active r) (fun i => (s.broken r i).card)
    (card_pos.mp (by omega))
  have pos := (s.degree_rule h rt hx).1
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (s.broken r x).card from pos)
  have endp := s.endpoint70 h rt hx hc
  rw [s.double_count h rt] at endp
  have other := mn c (s.neighbor_active h rt hc)
  refine ⟨_,pos,by omega,?_,s.degree_product h rt hx,s.averaged_degree h rt hx⟩
  rw [←s.double_count h rt,ordered]
  simpa using (sum_le_sum (s := s.active r) (f := fun _ => (s.broken r x).card)
    (g:=fun i=>(s.broken r i).card) mn)

theorem two70 (h : Moore G 57) (rt : s.Rooted r) (two : b=2) :
    32 ≤ s.pairs r ∧ (s.pairs r=32 → (s.active r).card=15 ∨ (s.active r).card=16) := by
  subst b
  have sz := s.sized
  have full := s.full_support h rt
  have high := card_le_card (s.active_sub r)
  rw [h.deg] at high
  obtain ⟨m,pos,edge,total,prod,bd⟩ := s.minimum70 h rt
  by_cases p : 33 ≤ s.pairs r
  · omega
  have lt : m ≤ 4 := by omega
  have lim := bd 14
  rw [show s.d=28 by omega] at lim
  interval_cases m <;> norm_num at total prod lim <;> omega

theorem four70 (h : Moore G 57) (rt : s.Rooted r) (four : b=4) :
    34 ≤ s.pairs r ∧ (s.pairs r=34 → (s.active r).card=11) := by
  subst b
  have sz := s.sized
  have full := s.full_support h rt
  have high := card_le_card (s.active_sub r)
  rw [h.deg] at high
  obtain ⟨m,pos,edge,total,prod,bd⟩ := s.minimum70 h rt
  by_cases p : 35 ≤ s.pairs r
  · omega
  have lt : m ≤ 6 := by omega
  have lim := bd 3
  rw [show s.d=14 by omega] at lim
  interval_cases m <;> norm_num at total prod lim <;> omega

theorem bounds70 (h : Moore G 57) (rt : s.Rooted r) :
    32 ≤ s.pairs r ∧ (4 ≤ b → 34 ≤ s.pairs r) ∧ (7 ≤ b → 38 ≤ s.pairs r) ∧
    (28 ≤ b → 43 ≤ s.pairs r) ∧
    ((s.active r).card<57 → (7 ≤ b → 40 ≤ s.pairs r) ∧ (8 ≤ b → 45 ≤ s.pairs r) ∧
    (14 ≤ b → 54 ≤ s.pairs r) ∧ (28 ≤ b → 56 ≤ s.pairs r)) := by
  have high := card_le_card (s.active_sub r)
  rw [h.deg] at high
  have cap := (s.degree_floor h rt).2
  have full := s.full_support h rt
  have two := s.two70 h rt
  have four := s.four70 h rt
  have eligible (u v : ℕ) (s1 : 2 ≤ u) (s2 : u*v=56) :
      (u=2 ∨ u=4 ∨ 7 ≤ u) ∧ (28 ≤ u → u < 56 → v=2) := by
    constructor
    · by_cases g : 7 ≤ u
      · omega
      interval_cases u <;> omega
    · intro q hi
      have := Nat.mul_le_mul_right v q
      by_contra p
      have le : v ≤ 1 := by omega
      interval_cases v <;> omega
  have ok := eligible _ _ s.lo s.sized
  have sp := s.pair_blocks70 h rt
  have hi := s.hi
  omega

theorem rooted70 (h : Moore G 57) (T : Refinement G r b) :
    let p := of_root h T
    32 ≤ p.pairs r ∧ (4 ≤ b → 34 ≤ p.pairs r) ∧ (7 ≤ b → 38 ≤ p.pairs r) ∧
    (28 ≤ b → 43 ≤ p.pairs r) ∧
    ((p.active r).card<57 → (7 ≤ b → 40 ≤ p.pairs r) ∧ (8 ≤ b → 45 ≤ p.pairs r) ∧
    (14 ≤ b → 54 ≤ p.pairs r) ∧ (28 ≤ b → 56 ≤ p.pairs r)) :=
  (of_root h T).bounds70 h (rooted_of_root h T)

#print axioms minimum70
#print axioms two70
#print axioms four70
#print axioms bounds70
#print axioms rooted70
theorem degree32 (h : Moore G 57) (rt : s.Rooted r) (two : b=2)
    (eq : s.pairs r = 32) :
    (s.active r).card = 16 ∧ ∀ a ∈ s.active r, (s.broken r a).card = 4 := by
  have sz : (s.active r).card = 16 := by
    have := (s.two70 h rt two).2 eq
    have := s.tight70 h rt
    omega
  have low (i : V) (hi : i ∈ s.active r) : 4 ≤ (s.broken r i).card := by
    have p := s.degree_product h rt hi
    rw [sz] at p
    omega
  have total : (∑ _i ∈ s.active r, (4:ℕ)) = ∑ i ∈ s.active r, (s.broken r i).card := by
    change _ = s.ordered r
    rw [sum_const,smul_eq_mul,sz,s.double_count h rt,eq]
  refine ⟨sz,?_⟩
  intro i hi
  exact ((sum_eq_sum_iff_of_le low).mp total i hi).symm

theorem degree34 (h : Moore G 57) (rt : s.Rooted r) (four : b=4)
    (eq : s.pairs r = 34) :
    (s.active r).card = 11 ∧
    (∀ a ∈ s.active r, (s.broken r a).card = 6 ∨ (s.broken r a).card = 7) ∧
    ((s.active r).filter fun a => (s.broken r a).card = 7).card = 2 ∧
    (∀ a ∈ s.active r, (s.broken r a).card = 7 → ∀ c ∈ s.broken r a,
       (s.broken r c).card = 6) := by
  have sz := (s.four70 h rt four).2 eq
  have low (i : V) (hi : i ∈ s.active r) : 6 ≤ (s.broken r i).card := by
    have p := s.degree_product h rt hi
    rw [sz] at p
    omega
  have cap (i : V) (hi : i ∈ s.active r) (j : V) (hj : j ∈ s.broken r i) :
      (s.broken r i).card + (s.broken r j).card ≤ 13 := by
    have e := s.endpoint70 h rt hi hj
    rw [s.double_count h rt,eq] at e
    omega
  have list (i : V) (hi : i ∈ s.active r) :
      (s.broken r i).card = 6 ∨ (s.broken r i).card = 7 := by
    have m := low i hi
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (s.broken r i).card by omega)
    have := cap i hi j hj
    have := low j (s.neighbor_active h rt hj)
    omega
  refine ⟨sz,list,?_,?_⟩
  · have e : s.ordered r = ∑ i ∈ s.active r, (6 + if (s.broken r i).card = 7 then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro i hi
      have := list i hi
      split_ifs <;> omega
    rw [s.double_count h rt,eq,sum_add_distrib,sum_const,smul_eq_mul,sz,sum_boole,Nat.cast_id] at e
    omega
  · intro i hi u j hj
    have := cap i hi j hj
    have := low j (s.neighbor_active h rt hj)
    omega

#print axioms degree32
#print axioms degree34
end Shortcuts.Horizon.Split
