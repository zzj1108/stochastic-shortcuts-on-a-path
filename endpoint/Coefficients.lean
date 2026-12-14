import FirstLevel
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}

variable {m J : ℕ} {x y : ℤ}

open Finset EndPell
open scoped Classical

def seeds (h : ℕ) (M : ℤ) :=
  (box h ×ˢ box h).filter fun p => seed p ∧ Pell.norm p.1 p.2=M

def plusCount (h : ℕ) := (seeds h (8*(h:ℤ)+1)).card
def minusCount (h : ℕ) := (seeds h (8*(h:ℤ)-1)).card

theorem mem_seeds {p : Point} (pos : 0<h) :
    p ∈ seeds h (j.M h) ↔ seed p ∧ Pell.norm p.1 p.2=j.M h := by
  rw [seeds,mem_filter]
  exact ⟨And.right,fun r => ⟨(mem_product.mp (inPool
    (b:=⟨h,j,p⟩) (J:=h) ⟨pos,le_rfl,r.1,r.2⟩)).2,r⟩⟩

theorem reduced_level (pos : 0<h) : limitAt (K*h) ↔ 0<minusCount h+plusCount h := by
  rw [level,minusCount,plusCount,(show ∀ i j : ℕ, 0 < i+j ↔ 0 < i ∨ 0<j by intros;omega),card_pos,card_pos]
  constructor
  · rintro ⟨_,z,w,p,q,t⟩
    have g : good (z,w) := ⟨p,q,by dsimp;omega⟩
    obtain ⟨r,k,u,v⟩ := reduce (z,w) g
    have e := Pell.orbit_norm r k
    rw [v] at e;dsimp only at e
    rcases t with a|a
    · exact Or.inr ⟨r,(mem_seeds (j:=.C) pos).mpr ⟨u,e.symm.trans a⟩⟩
    · exact Or.inl ⟨r,(mem_seeds (j:=.B) pos).mpr ⟨u,e.symm.trans a⟩⟩
  · rintro (⟨p,a⟩|⟨p,a⟩)
    · obtain ⟨u,v⟩ := (mem_seeds (j:=.B) pos).mp a
      exact ⟨pos,p.1,p.2,u.1.1,u.1.2.1,Or.inr v⟩
    · obtain ⟨u,v⟩ := (mem_seeds (j:=.C) pos).mp a
      exact ⟨pos,p.1,p.2,u.1.1,u.1.2.1,Or.inl v⟩

def selection (J : ℕ) (f : ℕ → Row → Prop) := (cat J).filter fun b => f b.h b.r
private theorem oneRow (pos : 0<h) (cap : h≤J) (f : ℕ → Row → Prop) (j : Row) :
    (((selection J f).filter (fun b => b.h=h)).filter (fun b => b.r=j)).card =
      if f h j then (seeds h (j.M h)).card else 0 := by
  by_cases a : f h j
  · rw [if_pos a]
    apply card_bij (fun b _ => b.p)
    · intro b u
      simp only [selection,mem_filter,mem_cat] at u
      have e := u.1.1.1.norm
      rw [u.1.2,u.2] at e
      exact (mem_seeds pos).mpr ⟨u.1.1.1.red,e⟩
    · rintro ⟨i,r,p⟩ u ⟨k,s,q⟩ v eq
      simp only [mem_filter] at u v
      simp only [Ticket.mk.injEq]
      exact ⟨u.1.2.trans v.1.2.symm,u.2.trans v.2.symm,eq⟩
    · intro p u
      have y := (mem_seeds pos).mp u
      refine ⟨⟨h,j,p⟩,?_,rfl⟩
      simp only [selection,mem_filter,mem_cat]
      exact ⟨⟨⟨⟨pos,cap,y.1,y.2⟩,a⟩,trivial⟩,trivial⟩
  · rw [if_neg a,card_eq_zero]
    apply eq_empty_of_forall_not_mem;intro b u
    simp only [selection,mem_filter] at u
    have y := u.1.1.2; rw [u.1.2,u.2] at y;exact a y

private theorem oneLevel (pos : 0<h) (cap : h≤J) (f : ℕ → Row → Prop) :
    ((selection J f).filter (fun b => b.h=h)).card =
      (if f h .A then plusCount h else 0)+(if f h .B then minusCount h else 0)+
      (if f h .C then plusCount h else 0)+(if f h .D then minusCount h else 0) := by
  rw [card_eq_sum_card_fiberwise (f:=Ticket.r) (t:=rows4)
    (fun b _ => by change b.r∈rows4;cases b.r <;> decide)]
  simp only [oneRow pos cap f,rows4,sum_insert (by decide : Row.A ∉ ({.B,.C,.D} : Finset Row)),
    sum_insert (by decide : Row.B ∉ ({.C,.D} : Finset Row)),sum_insert (by decide : Row.C ∉ ({.D} : Finset Row)),
    sum_singleton,Row.M,plusCount,minusCount,add_assoc]

theorem coeff (J : ℕ) (c : ℝ) :
    (chosen J c).card = ∑ i ∈ Icc 1 J,
      if K*(i:ℝ)<c then 2*(minusCount i+plusCount i) else
      if K*(i:ℝ)=c then minusCount i else 0 := by
  let f (h : ℕ) (r : Row) := K*h<c ∨ (K*h=c ∧ r=.D)
  rw [show chosen J c=selection J f by ext b;simp only [chosen,selection,mem_filter,f]]
  have d : (selection J f).toSet.MapsTo Ticket.h (Icc 1 J) := by
    intro b a
    change b∈selection J f at a
    simp only [selection,mem_filter] at a
    have g := mem_cat.mp a.1
    exact mem_Icc.mpr ⟨g.hp,g.cap⟩
  rw [card_eq_sum_card_fiberwise d]
  apply sum_congr rfl
  intro i u
  have g := mem_Icc.mp u
  rw [oneLevel g.1 g.2]
  rcases lt_trichotomy (K*i) c with v|v|v
  · simp [f,v];omega
  · simp [f,v]
  · simp [f,v.ne',not_lt.mpr v.le]

theorem rim_counts (hj : 0<J) : (rim J true).card=minusCount J ∧
    (rim J false).card=minusCount J+2*plusCount J := by
  have a (d : Bool) : rim J d=(selection J (fun _ r => r=.D ↔ d=true)).filter (fun b => b.h=J) := by
    ext b;simp only [selection,rim,mem_filter];tauto
  rw [a,a,oneLevel hj le_rfl,oneLevel hj le_rfl]
  simp;omega

#print axioms reduced_level
#print axioms coeff
#print axioms rim_counts
end Ends
