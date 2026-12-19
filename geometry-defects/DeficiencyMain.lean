import OddLinesMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
variable {L : Finset (Large G)} {i j k u v w : V}
variable (h : Moore G 57) (s : Family97 C x L) (t : L.card = 57)
variable (b : B ∈ L) (g : Arm107 C x B A)
variable {H J K M : Large G} {p q r a c : V}
local notation "μ" => mate128 C x L
variable (f : Exact153 C L)
include h f in
theorem local159 (m : x ∈ C.pts) :
    (omit154 L x).card ≤ 45 ∨ (omit154 L x).card = 57 := by
  by_cases l : 46 ≤ (omit154 L x).card
  · obtain ⟨R,a,b,c⟩ := extend158 h (family154 f m) l
    have e : R = omit154 L x := Subset.antisymm
      (fun B n => mem_filter.mpr ⟨f.all B (b.tight B n),b.out B n⟩) a
    exact .inr (e ▸ c)
  omega

include h f in
theorem moments159 :
    (∑ x ∈ C.pts, (omit154 L x).card) = L.card*57 ∧
    (∑ x ∈ C.pts, (omit154 L x).card^2) = L.card*(8*L.card+49) := by
  have cnt (P : Finset V) :
      (∑ x ∈ P, (omit154 L x).card) = ∑ B ∈ L, (P \ B.pts).card := by
    unfold omit154
    rw [degreeSum131 P L (fun x B => x ∉ B.pts)]
    apply sum_congr rfl
    intro B _
    congr 1
    ext
    simp
  have del (B : Large G) (b : B ∈ L) : (C.pts \ B.pts).card = 57 :=
    (sym B C).trans (f.adj B b)
  constructor
  · rw [cnt,sum_congr rfl del,sum_const,smul_eq_mul]
  have row (B : Large G) (b : B ∈ L) :
      (∑ x ∈ C.pts, if x ∉ B.pts then (omit154 L x).card else 0) = 8*L.card+49 := by
    have eq : C.pts.filter (fun x => x ∉ B.pts) = add B C := by ext; simp [add]
    have a (D : Large G) (d : D ∈ L) :
        (add B C \ D.pts).card = 8 + if D = B then 49 else 0 := by
      by_cases e : D = B
      · subst D
        have k : add B C \ B.pts = add B C := by ext; simp [add]
        rw [k,if_pos rfl]
        exact del B b
      have k : add B C \ D.pts = add B C ∩ add D C := by
        ext; simp only [add,mem_sdiff,mem_inter];tauto
      have i := single84 h ((sym B C).trans (f.adj B b)) (f.adj D d) (Ne.symm e)
      obtain ⟨y,p⟩ := card_pos.mp (show 0 < (pin B C D).card by omega)
      obtain ⟨l,j⟩ := mem_inter.mp p
      have o := (mem_sdiff.mp j).2
      rw [k,shared87 h (f.adj B b) (f.adj D d) (Ne.symm e) (mem_sdiff.mpr ⟨l,o⟩) j,
        h.coclique400 C.ind C.sz y o,if_neg e]
    rw [←sum_filter,eq,cnt,sum_congr rfl a,sum_add_distrib]
    simp [b,mul_comm]
  have sq (x : V) (_ : x ∈ C.pts) :
      (omit154 L x).card^2 = ∑ B ∈ L, if x ∉ B.pts then (omit154 L x).card else 0 := by
    rw [←sum_filter,sum_const,smul_eq_mul,pow_two]
    rfl
  rw [sum_congr rfl sq,sum_comm,sum_congr rfl row,sum_const,smul_eq_mul]

include h f in
theorem degree159 : L.card ≤ 320 ∨ L.card = 400 := by
  have a (x : V) (m : x ∈ C.pts) :
      102*(omit154 L x).card ≤ (omit154 L x).card^2+2565 := by
    rcases local159 h f m with l|l
    · nlinarith
    rw [l];decide
  have k := sum_le_sum a
  obtain ⟨i,j⟩ := moments159 h f
  rw [←mul_sum,i,sum_add_distrib,j,sum_const,smul_eq_mul,C.sz] at k
  have u := degree80 L h f.adj
  by_contra! bad
  have lo := bad.1
  have hi : L.card < 400 := by omega
  zify at k lo hi
  nlinarith
#print axioms local159
#print axioms moments159
#print axioms degree159

end Shortcuts.Horizon.Trade
