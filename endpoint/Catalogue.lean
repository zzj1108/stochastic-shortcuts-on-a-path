import PellCount
import Mathlib.Data.Nat.Sqrt
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}
open EndPell Finset Real
open scoped Classical
variable {J : ℕ} {b : Ticket} {L X Y : ℝ}

def rows4 : Finset Row := {.A,.B,.C,.D}
def box (J : ℕ) := Icc (0:ℤ) (Nat.sqrt (81*J):ℤ)
def pool (J : ℕ) := rows4 ×ˢ (box J ×ˢ box J)
def cat (J : ℕ) :=
  (((range (J+1)) ×ˢ pool J).image (fun a => Ticket.mk a.1 a.2.1 a.2.2)).filter
    (fun b => b.OK J)
theorem inPool (a : b.OK J) : (b.r,b.p) ∈ pool J := by
  have aux (x : ℤ) (h₀ : 0≤x) (h₁ : x^2≤81*(J:ℤ)) : x∈box J := by
    have h : x.toNat^2≤81*J := by
      exact_mod_cast (show (x.toNat:ℤ)^2≤81*(J:ℤ) by rw [Int.toNat_of_nonneg h₀];exact h₁)
    have e := Nat.le_sqrt'.mpr h
    exact mem_Icc.mpr ⟨h₀,by omega⟩
  have r : b.r∈rows4 := by cases b.r <;> decide
  exact mem_product.mpr ⟨r,mem_product.mpr ⟨aux _ a.red.1.1.le (Ticket.cap a).1,
    aux _ a.red.1.2.1 (Ticket.cap a).2⟩⟩
theorem mem_cat : b∈cat J ↔ b.OK J := by
  rw [cat,mem_filter]
  exact ⟨And.right,fun a => ⟨mem_image.mpr ⟨(b.h,b.r,b.p),
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le a.cap),inPool a⟩,rfl⟩,a⟩⟩

theorem cat_bound (hJ : 0<J) : (cat J).card≤1000*J := by
  have inj : Set.InjOn (fun b : Ticket => (b.r,b.p)) ↑(cat J) := by
    intro b ab d ad eq
    have m := (mem_cat.mp ab).norm
    have q := (mem_cat.mp ad).norm
    simp only [Prod.mk.injEq] at eq
    rw [eq.1,eq.2] at m
    have hh : b.h=d.h := by cases e : d.r <;> simp only [e,Row.M] at m q <;> omega
    cases b; cases d;simpa only [Ticket.mk.injEq] using And.intro hh eq
  have u := card_le_card_of_injOn (s:=cat J) (t:=pool J) _ (fun _ a => inPool (mem_cat.mp a)) inj
  refine u.trans ?_
  have d : rows4.card=4 := by decide
  have o : (box J).card=Nat.sqrt (81*J)+1 := by rw [box,Int.card_Icc];omega
  rw [pool,card_product,card_product,d,o]
  have l := Nat.sqrt_le (81*J)
  have b := Nat.sqrt_le_self (81*J)
  have t : Nat.sqrt (81*J)≤10*J := by nlinarith
  nlinarith

def floorSize (J : ℕ) : ℝ := (bound:ℝ)*J
theorem floor_bound (hJ : 0<J) : 1≤floorSize J ∧ 1000*(J:ℝ)≤floorSize J := by
  have l : 1≤(J:ℝ) := by exact_mod_cast hJ
  have b := mul_le_mul_of_nonneg_right bounds.1 (Nat.cast_nonneg (α:=ℝ) J)
  unfold floorSize;constructor <;> linarith only [l,b]

def packets (S : Finset Ticket) (L X : ℝ) :=
  S.biUnion (fun b => b.visits L X)

theorem in_packets {S : Finset Ticket} :
    n∈packets S L X ↔ L<(n:ℝ) ∧ (n:ℝ)≤X ∧ ∃ b ∈ S, ∃ k, b.sz k=n := by
  simp only [packets,mem_biUnion,Ticket.visits,mem_sel];aesop

theorem packet_count {S : Finset Ticket} (d : S⊆cat J) (hJ : 0<J)
    (hl : floorSize J≤L) (hx : L≤X) :
    |((packets S L X).card:ℝ)*rate-S.card*(log X-log L)|≤S.card*(2*log 16) := by
  have dis : (↑S : Set Ticket).PairwiseDisjoint (fun b => b.visits L X) := by
    intro b p e q ne
    apply Finset.disjoint_left.mpr
    intro n a u
    obtain ⟨l,_,k,rfl⟩ := mem_sel.mp a
    obtain ⟨_,_,i,g⟩ := mem_sel.mp u
    have small : bound*J≤b.sz k := by
      have x := hl.trans l.le
      unfold floorSize at x;exact_mod_cast x
    exact ne (Ticket.inject (mem_cat.mp (d p)) (mem_cat.mp (d q)) k i small g.symm).1
  rw [packets,card_biUnion dis,Nat.cast_sum,sum_mul]
  let f := fun b : Ticket => ((b.visits L X).card:ℝ)*rate-(log X-log L)
  have eq : ∑ b ∈ S, f b = ∑ b ∈ S, ((b.visits L X).card:ℝ)*rate -
      S.card*(log X-log L) := by simp [f,sum_sub_distrib,mul_sub]
  rw [←eq]
  apply (Finset.abs_sum_le_sum_abs f S).trans
  have g : ∑ b ∈ S, |f b| ≤ ∑ _b ∈ S, 2*log 16 := by
    apply sum_le_sum
    intro b h
    have ok := mem_cat.mp (d h)
    have lo : (b.sz 0:ℝ)≤1000*J := by exact_mod_cast Ticket.initial ok
    exact Ticket.count ok (lo.trans ((floor_bound hJ).2.trans hl)) hx
  simpa using g

#print axioms cat_bound
#print axioms packet_count
end Ends
