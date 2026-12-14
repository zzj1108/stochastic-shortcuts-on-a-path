import Spacing
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}

variable {m J : ℕ} {x y : ℤ}

open Finset
open scoped Classical

theorem first_orbits (l : T 1<(n:ℝ)) :
    visitsAt K n ↔ ∃ k, leftSeed.sz k=n ∨ rightSeed.sz k=n := by
  have t := peak (X:=n) (J:=1) (by decide) le_rfl
  have e : chosen 1 (K*1)={leftSeed,rightSeed} := by
    rw [chosen,first_cat]
    norm_num [six,filter_insert,filter_singleton,Ticket.mk.injEq,leftSeed,rightSeed];decide +kernel
  rw [Nat.cast_one,mul_one] at t
  rw [mul_one] at e; rw [e] at t
  have h := Finset.ext_iff.mp t n
  rw [mem_sel,in_packets,and_iff_right l,and_iff_right le_rfl,and_iff_right l,and_iff_right le_rfl] at h
  rw [h]
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro ⟨b,rfl|rfl,k,r⟩
    · exact ⟨k,Or.inl r⟩
    · exact ⟨k,Or.inr r⟩
  · rintro ⟨k,r|r⟩
    · exact ⟨_,Or.inl rfl,k,r⟩
    · exact ⟨_,Or.inr rfl,k,r⟩

theorem interlace (k : ℕ) :
    leftSeed.sz k<rightSeed.sz k ∧ rightSeed.sz k<leftSeed.sz (k+1) := by
  have aux (i : ℕ) :
      (leftSeed.coord i).1<(rightSeed.coord i).1 ∧
      (leftSeed.coord i).2<(rightSeed.coord i).2 ∧
      (rightSeed.coord i).1<(leftSeed.coord (i+1)).1 ∧
      (rightSeed.coord i).2<(leftSeed.coord (i+1)).2 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Ticket.step leftSeed (i+1),Ticket.step leftSeed i,Ticket.step rightSeed i]
      rw [Ticket.step leftSeed i] at ih
      simp only [Pell.step] at ih ⊢;omega
  have h := aux k
  have a := Ticket.sz_eq leftOK k
  have b := Ticket.sz_eq rightOK k
  have c := Ticket.sz_eq leftOK (k+1)
  rw [show leftSeed.r.lag=2 from rfl] at a c
  rw [show rightSeed.r.lag=2 from rfl] at b;omega

theorem alternate (k : ℕ) (l : T 1<(leftSeed.sz k:ℝ)) :
    visitsAt K (leftSeed.sz k) ∧ Next K (leftSeed.sz k) (rightSeed.sz k) ∧
    Next K (rightSeed.sz k) (leftSeed.sz (k+1)) := by
  obtain ⟨a,b⟩ := interlace k
  have u : T 1<(rightSeed.sz k:ℝ) := l.trans (by exact_mod_cast a)
  have v : T 1<(leftSeed.sz (k+1):ℝ) := u.trans (by exact_mod_cast b)
  refine ⟨(first_orbits l).mpr ⟨k,Or.inl rfl⟩,
    ⟨a,(first_orbits u).mpr ⟨k,Or.inr rfl⟩,?_⟩,⟨b,(first_orbits v).mpr ⟨k+1,Or.inl rfl⟩,?_⟩⟩
  · intro i p z
    obtain ⟨j,rfl|rfl⟩ := (first_orbits (l.trans (by exact_mod_cast p))).mp z
    · exact b.le.trans ((Ticket.sz_mono leftOK).monotone ((Ticket.sz_mono leftOK).lt_iff_lt.mp p))
    · apply (Ticket.sz_mono rightOK).monotone
      by_contra! r
      have d := (Ticket.sz_mono leftOK).monotone (show j+1≤k by omega)
      have s := (interlace j).2;omega
  · intro i p z
    obtain ⟨j,rfl|rfl⟩ := (first_orbits (u.trans (by exact_mod_cast p))).mp z
    · exact (Ticket.sz_mono leftOK).monotone ((Ticket.sz_mono leftOK).lt_iff_lt.mp (a.trans p))
    · exact (interlace (k+1)).1.le.trans ((Ticket.sz_mono rightOK).monotone
        ((Ticket.sz_mono rightOK).lt_iff_lt.mp p))

theorem recurrence (b : Ticket) (h : b.OK J) (d : b.r=.D) (k : ℕ) :
    b.sz (k+2)+b.sz k+8=6*b.sz (k+1) := by
  have a := Ticket.sz_eq h k
  have g := Ticket.sz_eq h (k+1)
  have e := Ticket.sz_eq h (k+2)
  rw [d] at a e g
  rw [Ticket.step] at g
  rw [Ticket.step,Ticket.step] at e
  simp only [Pell.step,Row.lag] at a e g;omega

theorem starts : leftSeed.sz 0=11 ∧ leftSeed.sz 1=55 ∧
    rightSeed.sz 0=21 ∧ rightSeed.sz 1=113 := by decide

#print axioms first_orbits
#print axioms alternate
#print axioms recurrence
#print axioms starts
end Ends
