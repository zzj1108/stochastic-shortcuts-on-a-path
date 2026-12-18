import Support60
import Propagation60
import Arithmetic60
import Local60

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Split
open Finset Matrix
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {b : ℕ}
variable (s : Split G b) {r x y a c : V}

noncomputable section
open scoped Classical
def active (r : V) := (G.N r).filter fun a => ∃ x ∈ branch G r a, ∃ y, s.D x y ≠ 0
def broken (r a : V) := (G.N r).filter fun c =>
  ∃ y ∈ branch G r a, ∃ x ∈ branch G r c, s.D x y ≠ 0
def ordered (r : V) := ∑ a ∈ s.active r,(s.broken r a).card

theorem first (h : Moore G 57) (rt : s.Rooted r) (ne : s.D x y ≠ 0) :
    ∃ a ∈ s.active r, x ∈ branch G r a := by
  have p := (s.failure_witness h rt ne).1
  rw [rt x] at p
  obtain ⟨a,t,u,_⟩ := mem_fiber.mp p
  exact ⟨a,mem_filter.mpr ⟨t,x,u,y,ne⟩,u⟩

theorem active_sub (r : V) : s.active r ⊆ G.N r := filter_subset _ _

theorem nine (h : Moore G 57) (rt : s.Rooted r) : 9 ≤ (s.active r).card := by
  obtain ⟨x,⟨y,ne⟩,U,ux,sz,t⟩ := s.supported_neighbors h
  obtain ⟨a,act,hx⟩ := s.first h rt ne
  have pick (u : ↥U) : ∃ c : ↥((s.active r).erase a), u.val ∈ branch G r c.val := by
    obtain ⟨z,p⟩ := t u u.property
    obtain ⟨c,q,m⟩ := s.first h rt p
    have e : c ≠ a := by rintro rfl;exact h.branch_free hx m (ux u.property)
    exact ⟨⟨c,mem_erase.mpr ⟨e,q⟩⟩,m⟩
  choose parent hp using pick
  have inj : Function.Injective parent := by
    intro i j eq
    have p := hp i
    rw [eq] at p
    obtain ⟨neq,D⟩ := mem_erase.mp (parent j).property
    exact Subtype.ext ((h.mate (s.active_sub r act) (s.active_sub r D) neq.symm hx).unique
      ⟨p,ux i.property⟩ ⟨hp j,ux j.property⟩)
  have bound := card_le_card_of_injective inj
  rw [card_erase_of_mem act] at bound
  omega

theorem strict_sub (h : Moore G 57) (rt : s.Rooted r) (a : V) :
    s.broken r a ⊆ (s.active r).erase a := by
  intro c t
  obtain ⟨hc,y,hy,x,hx,e⟩ := mem_filter.mp t
  have p := (s.failure_witness h rt e).2.2.1
  have ca : c ≠ a := by rintro rfl;rw [rt x,h.fiber_eq hc hx] at p;exact p hy
  exact mem_erase.mpr ⟨ca,mem_filter.mpr ⟨hc,x,hx,y,e⟩⟩

theorem positive (h : Moore G 57) (ne : s.D y x ≠ 0) : ∃ z, 0 < s.D z y := by
  by_contra! t
  have q : (∑ z, s.D z y)=0 := by
    have e := congrArg (fun M : Matrix V V ℚ => M y y) (s.zero_sum_D h)
    simpa [Matrix.mul_apply,onesQ] using e
  have uni := (sum_eq_sum_iff_of_le (s := univ) (f := fun z => s.D z y)
    (g := fun _ => (0:ℚ)) (fun z _ => t z)).mp (by simpa using q)
  exact ne (by rw [s.flip,uni x (mem_univ _),neg_zero])

theorem degree_rule (h : Moore G 57) (rt : s.Rooted r) (ha : a ∈ s.active r) :
    1 ≤ (s.broken r a).card ∧ (s.broken r a).card < (s.active r).card ∧
    57 - (s.active r).card ≤ ((s.broken r a).card-1)*(s.d-1) := by
  obtain ⟨_,y,hy,u,q⟩ := mem_filter.mp ha
  have mem (z : V) (p : s.D z y ≠ 0) : ∃ c ∈ s.broken r a, z ∈ branch G r c := by
    obtain ⟨c,act,hz⟩ := s.first h rt p
    exact ⟨c,mem_filter.mpr ⟨s.active_sub r act,y,hy,z,hz,p⟩,hz⟩
  obtain ⟨z,zp⟩ := s.positive h q
  obtain ⟨c,t,_⟩ := mem z zp.ne'
  have lt := card_le_card (s.strict_sub h rt a)
  rw [card_erase_of_mem ha] at lt
  have ge : 0 < (s.broken r a).card := card_pos.mpr ⟨c,t⟩
  refine ⟨ge,by omega,?_⟩
  apply h.propagation (s.active_sub r) ((s.strict_sub h rt a).trans (erase_subset _ _))
    (f := fun z => s.D z y) mem _ ⟨z,zp⟩
  · intro i v
    exact (s.sign_bound h rt (mem_filter.mp v).1 y).1
  · intro i hi outside w hw
    have zero (j : V) : s.D w j = 0 := by
      by_contra n
      exact outside (mem_filter.mpr ⟨hi,w,hw,j,n⟩)
    rw [← G.mul_row]
    exact s.row_zero h zero y

theorem pair_criterion (h : Moore G 57) (rt : s.Rooted r) (ha : a ∈ G.N r)
    (hc : c ∈ G.N r) (ac : a ≠ c) :
    c ∈ s.broken r a ↔ ∃ y ∈ branch G r a, ∃ x ∈ branch G r c,
      ∃ u ∈ branch G r a, ∃ v ∈ branch G r c,
      u ∈ G.N x ∧ v ∈ G.N y ∧ ¬(u ∈ s.C y ↔ v ∈ s.C x) := by
  constructor
  · intro p
    obtain ⟨_,y,hy,x,hx,ne⟩ := mem_filter.mp p
    obtain ⟨_,_,_,v,hv,u,hu,eu,ev,k⟩ := s.failure_witness h rt ne
    rw [rt x,h.fiber_eq hc hx] at hv
    rw [rt y,h.fiber_eq ha hy] at hu
    exact ⟨y,hy,x,hx,u,hu,v,hv,eu,ev,fun t => k t.symm⟩
  · rintro ⟨y,hy,x,hx,u,hu,v,hv,eu,ev,k⟩
    refine mem_filter.mpr ⟨hc,y,hy,x,hx,?_⟩
    unfold D
    rw [s.mate_formula h rt hc ha ac.symm hx hy hv ev hu eu]
    have pos : (0:ℚ) < b := by exact_mod_cast (show 0 < b from lt_of_lt_of_le (by decide : 0<2) s.lo)
    split_ifs <;> first | linarith | tauto

theorem quantitative (h : Moore G 57) (rt : s.Rooted r) :
    9 ≤ (s.active r).card ∧ b+2 ≤ (s.active r).card ∧
    27 ≤ s.ordered r ∧ (4 ≤ b → 45 ≤ s.ordered r) ∧ (7 ≤ b → 57 ≤ s.ordered r) := by
  have l := s.nine h rt
  have u := card_le_card (s.active_sub r)
  rw [h.deg] at u
  exact ⟨l,mismatch_bound s.sized s.lo s.hi l u (g:=fun i => (s.broken r i).card)
    (fun _ ha => s.degree_rule h rt ha)⟩

#print axioms nine
#print axioms degree_rule
#print axioms pair_criterion
#print axioms quantitative
/-- Count each failed matching once, with an arbitrary order on vertices. -/
def indicator (r a c : V) : ℕ :=
  if c ∈ s.broken r a ∧ Fintype.equivFin V a < Fintype.equivFin V c then 1 else 0

def pairs (r : V) := ∑ a ∈ s.active r, ∑ c ∈ s.active r, s.indicator r a c

theorem reverse_edge (ha : a ∈ G.N r) (hc : c ∈ G.N r) :
    c ∈ s.broken r a ↔ a ∈ s.broken r c := by
  constructor
  · intro e
    obtain ⟨_,y,hy,x,hx,w⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨ha,x,hx,y,hy,by rw [s.flip];exact neg_ne_zero.mpr w⟩
  · intro e
    obtain ⟨_,y,hy,x,hx,w⟩ := mem_filter.mp e
    exact mem_filter.mpr ⟨hc,x,hx,y,hy,by rw [s.flip];exact neg_ne_zero.mpr w⟩

theorem double_count (h : Moore G 57) (rt : s.Rooted r) :
    s.ordered r = 2 * s.pairs r := by
  have pt (a : V) (ha : a ∈ s.active r) (c : V) (hc : c ∈ s.active r) :
      (if c ∈ s.broken r a then 1 else 0 : ℕ) = s.indicator r a c + s.indicator r c a := by
    unfold indicator
    simp only [← s.reverse_edge (s.active_sub r ha) (s.active_sub r hc)]
    by_cases m : c ∈ s.broken r a
    · have p := (mem_erase.mp (s.strict_sub h rt a m)).1
      rcases lt_or_gt_of_ne ((Fintype.equivFin V).injective.ne p) with l|l
      · simp [m,l,not_lt.mpr l.le]
      · simp [m,l,not_lt.mpr l.le]
    · simp [m]
  have q (a : V) (ha : a ∈ s.active r) : (s.broken r a).card =
      ∑ c ∈ s.active r, (s.indicator r a c + s.indicator r c a) := by
    have t : (s.active r).filter (fun c => c ∈ s.broken r a) = s.broken r a := by
      ext c
      exact mem_filter.trans (and_iff_right_of_imp fun hc => (mem_erase.mp
        (s.strict_sub h rt a hc)).2)
    rw [← sum_congr (rfl : s.active r = s.active r) (pt a ha),← sum_filter,t]
    simp
  unfold ordered pairs
  rw [sum_congr rfl q]
  simp only [sum_add_distrib]
  rw [sum_comm (s := s.active r) (t := s.active r) (f := fun a c => s.indicator r c a), two_mul]

theorem unordered_bound (h : Moore G 57) (rt : s.Rooted r) :
    9 ≤ (s.active r).card ∧ b+2 ≤ (s.active r).card ∧ 14 ≤ s.pairs r ∧
    (4 ≤ b → 23 ≤ s.pairs r) ∧ (7 ≤ b → 29 ≤ s.pairs r) := by
  have t := s.quantitative h rt
  rw [s.double_count h rt] at t
  omega

theorem rooted_bound (h : Moore G 57) (T : Refinement G r b) :
    let p := of_root h T
    9 ≤ (p.active r).card ∧ b+2 ≤ (p.active r).card ∧ 14 ≤ p.pairs r ∧
    (4 ≤ b → 23 ≤ p.pairs r) ∧ (7 ≤ b → 29 ≤ p.pairs r) :=
  (of_root h T).unordered_bound h (rooted_of_root h T)

#print axioms reverse_edge
#print axioms double_count
#print axioms unordered_bound
#print axioms rooted_bound
/-- When one branch is compatible with every other one, the minimum
positive degree cannot be one. -/
theorem anchored_bound (h : Moore G 57) (rt : s.Rooted r) (ha : a ∈ G.N r)
    (good : s.broken r a = ∅) :
    (7 ≤ b → 36 ≤ s.pairs r) ∧ (8 ≤ b → 45 ≤ s.pairs r) ∧
    (14 ≤ b → 54 ≤ s.pairs r) ∧ (28 ≤ b → 56 ≤ s.pairs r) := by
  have sub : s.active r ⊆ (G.N r).erase a := by
    intro i t
    have ne : i ≠ a := by
      rintro rfl
      have p := (s.degree_rule h rt t).1
      rw [good,card_empty] at p
      omega
    exact mem_erase.mpr ⟨ne,s.active_sub r t⟩
  have high := card_le_card sub
  rw [card_erase_of_mem ha,h.deg] at high
  have low := s.nine h rt
  have blo := (s.quantitative h rt).2.1
  let g := fun i => (s.broken r i).card
  obtain ⟨x,hx,mn⟩ := exists_min_image (s.active r) g (card_pos.mp (by omega))
  have total : (s.active r).card * g x ≤ 2 * s.pairs r := by
    rw [← s.double_count h rt,ordered]
    simpa using (sum_le_sum (s := s.active r) (f := fun _ => g x) (g := g) mn)
  have bound : 57-(s.active r).card ≤ (g x-1)*(s.d-1) := (s.degree_rule h rt hx).2.2
  have za := s.sized
  have p : 7 ≤ b → s.d ≤ 8 := by
    intro u
    have := Nat.mul_le_mul_right s.d u
    omega
  have q : 8 ≤ b → s.d ≤ 7 := by
    intro u
    have := Nat.mul_le_mul_right s.d u
    omega
  have z : 14 ≤ b → s.d ≤ 4 := by
    intro u
    have := Nat.mul_le_mul_right s.d u
    omega
  have k : 28 ≤ b → s.d ≤ 2 := by
    intro u
    have := Nat.mul_le_mul_right s.d u
    omega
  by_cases big : 13 ≤ g x
  · have := Nat.mul_le_mul_left (s.active r).card big
    omega
  have small : g x ≤ 12 := by omega
  interval_cases g x <;> norm_num at total bound <;> omega

#print axioms anchored_bound
end
end Shortcuts.Horizon.Split
