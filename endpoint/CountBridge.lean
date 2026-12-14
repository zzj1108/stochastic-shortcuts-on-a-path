import Catalogue
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}
open EndPell Finset Real
open scoped Classical
variable {J : ℕ} {b : Ticket} {L X Y : ℝ}


def visitsAt (c : ℝ) (n : ℕ) := ∃ p : ℝ, Threshold n p ∧ (n:ℝ)^2*p≤c
def totalCount (c X : ℝ) : ℝ := (sel 0 X (visitsAt c)).card
def T (J : ℕ) : ℝ := 100*floorSize J
def chosen (J : ℕ) (c : ℝ) :=
  (cat J).filter fun b => K*b.h<c ∨ (K*b.h=c ∧ b.r=.D)

theorem above (hj : 0<J) (l : T J<(n:ℝ)) :
    bound≤n ∧ bound*J≤n ∧ 0<(n:ℝ) := by
  have g := floor_bound hj
  unfold T at l
  have r : bound*J≤n := by
    exact_mod_cast (show (bound:ℝ)*J≤(n:ℝ) by change floorSize J≤_;linarith [g.1])
  exact ⟨(Nat.le_mul_of_pos_right bound hj).trans r,r,by linarith [g.1]⟩
theorem realVisit {c : ℝ} (a : bound≤n) : visitsAt c n ↔ W n≤c := by
  have hp := (ready a).2.2.2
  refine ⟨?_,fun l => ⟨_,hp,l⟩⟩
  rintro ⟨p,ht,g⟩;rw [threshold_unique ht hp] at g;exact g

theorem project (hj : 0<J) (l : T J<(n:ℝ)) (m : W n≤K*J+1) :
    ∃ b ∈ cat J, ∃ k, b.sz k=n := by
  obtain ⟨bn,bj,nn⟩ := above hj l
  have cap : W n≤100*(J:ℝ) := by
    have jp : 1≤(J:ℝ) := by exact_mod_cast hj
    linarith only [m,jp,mul_le_mul_of_nonneg_right scale.2.1.le (Nat.cast_nonneg (α:=ℝ) J)]
  have bd : (bound:ℝ)*W n≤n := by
    unfold T floorSize at l
    linarith only [l,mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) bound)]
  obtain ⟨h,j,z,w,a,c⟩ := close_fwd bn bd
  have he : h≤J := by
    by_contra! q
    have u : (J:ℝ)+1≤h := by exact_mod_cast q
    linarith only [m,(abs_lt.mp c.err.2.1).1,scale.1,
      mul_le_mul_of_nonneg_left u (show 0≤K by linarith [scale.1])]
  obtain ⟨b,bok,_,_,g⟩ := Ticket.capture a c.small he
  exact ⟨b,mem_cat.mpr bok,g⟩

theorem cert (hj : 0<J) (l : T J<(n:ℝ)) (a : b∈cat J) {k : ℕ} (e : b.sz k=n) :
    Close n b.h b.r := by
  have ok := mem_cat.mp a
  have g := Ticket.hit ok k;rw [e] at g
  exact close_back g ((Nat.mul_le_mul_left bound ok.cap).trans (above hj l).2.1)

theorem hole (hj : 0<J) (l : T J<(n:ℝ)) (a : b∈cat J) {k : ℕ} (e : b.sz k=n)
    (p : b.h<J) : W n<K*J-1 := by
  have v := cert hj l a e
  have u : (b.h:ℝ)+1≤J := by exact_mod_cast p
  linarith only [(abs_lt.mp v.err.2.1).2,scale.1,
    mul_le_mul_of_nonneg_left u (show 0≤K by linarith [scale.1])]

theorem peak (hj : 0<J) (l : T J≤L) :
    sel L X (visitsAt (K*J)) = packets (chosen J (K*J)) L X := by
  have aux {n : ℕ} (a : L<(n:ℝ)) (b : Ticket) (v : b∈cat J) (k : ℕ) (e : b.sz k=n) :
      visitsAt (K*J) n ↔ b∈chosen J (K*J) := by
    have g := l.trans_lt a
    rw [realVisit (above hj g).1,chosen,mem_filter,and_iff_right v]
    rcases (mem_cat.mp v).cap.eq_or_lt with r|r
    · have m := (cert hj g v e).err.2.2
      rw [r] at m ⊢
      simpa [le_iff_lt_or_eq,m.2] using m.1
    · exact iff_of_true (by linarith [hole hj g v e r])
        (Or.inl (mul_lt_mul_of_pos_left (by exact_mod_cast r) (by linarith [scale.1])))
  ext n
  rw [mem_sel,in_packets]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨a,u,v⟩ := h
    have g := l.trans_lt a
    obtain ⟨b,w,k,e⟩ := project hj g ((realVisit (above hj g).1).mp v |>.trans (by linarith))
    exact ⟨a,u,b,(aux a b w k e).mp v,k,e⟩
  · obtain ⟨a,u,b,w,k,e⟩ := h
    exact ⟨a,u,(aux a b (mem_filter.mp w).1 k e).mpr w⟩

theorem prefix_error (P : ℕ → Prop) (hl : 0≤L) :
    0≤((sel 0 X P).card:ℝ)-(sel L X P).card ∧
    ((sel 0 X P).card:ℝ)-(sel L X P).card≤L := by
  have sub : sel L X P⊆sel 0 X P := by
    intro i h
    obtain ⟨a,u,q⟩ := mem_sel.mp h
    exact mem_sel.mpr ⟨hl.trans_lt a,u,q⟩
  have d : (sel 0 X P \ sel L X P)⊆Ioc (0:ℕ) ⌊L⌋₊ := by
    intro i h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    obtain ⟨p,q,r⟩ := mem_sel.mp a
    exact mem_Ioc.mpr ⟨by exact_mod_cast p,Nat.le_floor
      (le_of_not_gt (fun t => b (mem_sel.mpr ⟨t,q,r⟩)))⟩
  have g := card_le_card d
  rw [Nat.card_Ioc,Nat.sub_zero] at g
  have z : (sel 0 X P).card≤⌊L⌋₊+(sel L X P).card := by
    have e := card_sdiff_add_card_eq_card sub;omega
  exact ⟨sub_nonneg.mpr (by exact_mod_cast card_le_card sub),
    (show ((sel 0 X P).card:ℝ)-(sel L X P).card≤⌊L⌋₊ by
      rw [sub_le_iff_le_add];exact_mod_cast z).trans (Nat.floor_le hl)⟩
end Ends
