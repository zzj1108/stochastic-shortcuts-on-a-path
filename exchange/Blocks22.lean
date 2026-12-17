import Slopes22
import Cuts22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

def span (e : Chord n) := e.2.val-e.1.val

theorem admissible_span (e : Chord n) : admissible e ↔ 2≤span e := by
  unfold admissible span;omega

theorem span_bound {e : Chord n} (ok : admissible e) (es : Net n) :
    residual e es≤span e := by
  have h:=backbone es e.1 e.2
  unfold admissible at ok
  unfold residual span;omega

theorem transfer {P : Fin n→ℤ} {M : ℤ} (es : Net n)
    (base : ∀ i j, PathAdj i j → |P j-P i|≤M)
    (coll : ∀ e∈es, P e.2=P e.1) (pm:0<M) :
    ∀ i j, links es i j → |P j-P i|≤M := by
  induction es with
  | nil=>exact base
  | cons e es ih=>
    intro i j h
    have a:=coll e (by simp)
    rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ih (fun f b=>coll f (by simp [b])) _ _ h
    · rw [a,sub_self,abs_zero];omega
    · rw [a,sub_self,abs_zero];omega

theorem along {P : Fin n→ℤ} {M : ℤ} {es : Net n}
    (step : ∀ i j, links es i j → |P j-P i|≤M)
    {i j : Fin n} {k : ℕ} (w : Walk (links es) i j k) :
    |P j-P i|≤(k:ℤ)*M := by
  induction w with
  | nil =>simp
  | @cons i z j k ed _ ih =>
    rw [show P j-P i=P j-P z+(P z-P i) by ring]
    apply (abs_add_le _ _).trans
    push_cast
    linarith only [step _ _ ed,ih]

theorem protected_block (es : Net n) {s m : ℕ} (enough : es.length<m) (room : m*s<n)
    (hs:2≤s) :
    ∃ e : Chord n, admissible e ∧ e∉es ∧ span e=s ∧
      (∃ i<m, e.1.val=i*s ∧ e.2.val=(i+1)*s) ∧
      ∀ fs : Net n, (∀ f∈fs, f∈es) → residual e fs=s := by
  obtain ⟨u,⟨j,hj,hz⟩,ker⟩:=annihilate m (es.map (rowOf s)) (by simpa)
  obtain ⟨i,hi,h⟩:=peak u (m:=m) (by omega)
  let M:=|u i|
  have pos:0<M:=(abs_pos.mpr hz).trans_le (h j hj)
  let P : Fin n→ℤ:=fun t=>value s m u t.val
  have base : ∀ a b, PathAdj a b → |P b-P a|≤M :=
    fun _ _ l=>edge_step s m u pos h l
  have coll : ∀ f∈es, P f.2=P f.1 := by
    intro f l
    have k:=ker (rowOf s f) (List.mem_map_of_mem l)
    rw [zero_chord] at k
    exact sub_eq_zero.mp k
  have r: (i+1)*s<n := (Nat.mul_le_mul_right _ hi).trans_lt room
  let e : Chord n := (⟨i*s,by rw [Nat.succ_mul] at r;omega⟩,⟨(i+1)*s,r⟩)
  have eq : span e=s := by simp [span,e,Nat.succ_mul]
  have ok:admissible e := (admissible_span _).mpr (by rw [eq];exact hs)
  have jump : |P e.2-P e.1|=(s:ℤ)*M := by
    simp only [P,e,interval_eval,if_pos hi,abs_mul,abs_of_nonneg (Int.natCast_nonneg s),M]
  have miss : e∉es := by
    intro g
    rw [coll e g,sub_self,abs_zero] at jump
    have q : 0<(s:ℤ)*M := mul_pos (by omega) pos
    omega
  refine ⟨e,ok,miss,eq,⟨i,hi,rfl,rfl⟩,?_⟩
  intro fs sub
  have step := transfer fs base (fun f l=>coll f (sub f l)) pos
  have k:=along step (shortest fs e.1 e.2).1
  rw [jump] at k
  have l : (s:ℤ)≤(residual e fs:ℤ):=le_of_mul_le_mul_right k pos
  have z:=span_bound ok fs
  omega

#print axioms protected_block
end Reentry.Exchange
