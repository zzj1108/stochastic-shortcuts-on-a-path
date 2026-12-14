import FixedLaw
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace Ends
open PathLaw Shortcuts Shortcuts.Spectrum Filter Topology
variable {n h : ℕ} {t : ℝ} {f : Frame n t} {j : Row} {z w : ℤ}
open EndPell Finset Real
open scoped Classical
variable {J : ℕ} {b : Ticket} {L X Y : ℝ}


def rim (J : ℕ) (down : Bool) :=
  (cat J).filter fun b => b.h=J ∧ (b.r=.D ↔ down=true)

def left (J : ℕ) (down : Bool) (ε : ℝ) := if down then K*J-ε else K*J
def right (J : ℕ) (down : Bool) (ε : ℝ) := if down then K*J else K*J+ε
def extraVisit (J : ℕ) (down : Bool) (ε : ℝ) (n : ℕ) :=
  visitsAt (right J down ε) n ∧ ¬ visitsAt (left J down ε) n

theorem delta_eq (J : ℕ) (d : Bool) {ε : ℝ} (ep : 0<ε) (X : ℝ) :
    totalCount (right J d ε) X-totalCount (left J d ε) X=
    ((sel 0 X (extraVisit J d ε)).card:ℝ) := by
  let A := sel 0 X (visitsAt (right J d ε))
  let B := sel 0 X (visitsAt (left J d ε))
  have a : left J d ε≤right J d ε := by cases d <;> simp [left,right,ep.le]
  have b : B⊆A := by
    intro n h
    obtain ⟨l,u,p,t,k⟩ := mem_sel.mp h
    exact mem_sel.mpr ⟨l,u,p,t,k.trans a⟩
  have e : sel 0 X (extraVisit J d ε)=A \ B := by
    ext n
    simp only [A,B,mem_sdiff,mem_sel,extraVisit]
    tauto
  rw [e, sub_eq_iff_eq_add]
  change (A.card:ℝ)=↑(A \ B).card+↑B.card
  exact_mod_cast (card_sdiff_add_card_eq_card b).symm

theorem outside (hj : 0<J) (d : Bool) {ε : ℝ} (ep : 0<ε) (e : ε≤1)
    (v : n∈sel (T J) X (extraVisit J d ε)) :
    n∈packets (rim J d) (max (T J) (1/(2*ε))) X := by
  obtain ⟨l,u,y,w⟩ := mem_sel.mp v
  obtain ⟨g,_,p⟩ := above hj l
  rw [realVisit g] at y w
  have t := lt_of_not_ge w
  have mx : W n≤K*J+1 := by cases d <;> simp only [right,Bool.false_eq_true,↓reduceIte] at y <;> linarith
  have mn : K*J-1<W n := by cases d <;> simp only [left,Bool.false_eq_true,↓reduceIte] at t <;> linarith
  obtain ⟨b,bm,k,e'⟩ := project hj l mx
  have q : b.h=J := (mem_cat.mp bm).cap.eq_or_lt.resolve_right
    (fun h => not_lt.mpr mn.le (hole hj l bm e' h))
  have c := cert hj l bm e';rw [q] at c
  have lo := c.lo
  have j' : 1≤(J:ℝ) := by exact_mod_cast hj
  rw [in_packets]
  have dir : b.r=.D ↔ d=true := by
    rw [←c.err.2.2.1]
    cases d
    · simp only [left,Bool.false_eq_true,↓reduceIte] at t
      exact iff_of_false (not_lt.mpr t.le) (by decide)
    · simp only [right,↓reduceIte] at y
      exact iff_of_true (lt_of_le_of_ne y c.err.2.2.2) rfl
  refine ⟨max_lt l ?_,u,b,mem_filter.mpr ⟨bm,q,dir⟩,k,e'⟩
  have v' : sign b.r*(W n-K*J)≤ε := by
    cases d
    · have h : b.r≠.D := fun h => by cases dir.mp h
      simp only [right,Bool.false_eq_true,↓reduceIte] at y
      rw [show sign b.r=1 by simp [sign,h]];linarith
    · simp only [left,↓reduceIte] at t
      rw [dir.mpr rfl,show sign .D= -1 by rfl];linarith
  rw [div_lt_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left v' p.le,lo,j']

theorem inside (hj : 0<J) (d : Bool) {ε : ℝ} (ep : 0<ε) (e : ε≤1)
    (v : n∈packets (rim J d) (T J/ε) X) :
    n∈sel (T J) X (extraVisit J d ε) := by
  obtain ⟨l,u,b,bm,k,e'⟩ := in_packets.mp v
  obtain ⟨m,q,dir⟩ := mem_filter.mp bm
  have t := (div_lt_iff₀ ep).mp l
  have h : T J<(n:ℝ) := t.trans_le (mul_le_of_le_one_right (by positivity) e)
  obtain ⟨g,_,p⟩ := above hj h
  have c := cert hj h m e'
  rw [q] at c
  have hi := c.hi
  have aux : 600*J≤T J := by unfold T;linarith [(floor_bound hj).2,(floor_bound hj).1]
  have f : sign b.r*(W n-K*J)<ε := lt_of_mul_lt_mul_left (hi.trans_lt (aux.trans_lt t)) p.le
  rw [mem_sel,extraVisit,realVisit g,realVisit g]
  refine ⟨h,u,?_⟩
  cases d
  · have h' : b.r≠.D := fun h => by cases dir.mp h
    have y := lt_of_le_of_ne (le_of_not_gt (mt c.err.2.2.1.mp h')) c.err.2.2.2.symm
    rw [show sign b.r=1 by simp [sign,h']] at f
    simp only [left,right,Bool.false_eq_true,↓reduceIte];constructor <;> linarith
  · have y := c.err.2.2.1.mpr (dir.mpr rfl)
    rw [dir.mpr rfl,show sign .D= -1 by rfl] at f
    simp only [left,right,↓reduceIte];constructor <;> linarith
#print axioms inside
#print axioms outside
end Ends
