import Kernel22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

def coord (s t i : ℕ) : ℤ := ↑(min t ((i+1)*s)) - (min t (i*s):ℕ)
def value (s m : ℕ) (u : Vec) (t : ℕ) := dot (coord s t) u m
def rowOf (s : ℕ) (e : Chord n) : Vec :=
  fun i=>coord s e.2.val i - coord s e.1.val i

theorem zero_chord (s m : ℕ) (u : Vec) (e : Chord n) :
    dot (rowOf s e) u m=value s m u e.2.val-value s m u e.1.val := by
  unfold value
  induction m with
  | zero=>rfl
  | succ k ih=>rw [dot,ih,dot,dot];unfold rowOf;ring

theorem interval_eval (s m : ℕ) (u : Vec) (i : ℕ) :
    value s m u ((i+1)*s)-value s m u (i*s) = if i<m then (s:ℤ)*u i else 0 := by
  unfold value
  induction m with
  | zero=>simp [dot]
  | succ k ih=>
    rw [dot,dot,show ∀ a b c d:ℤ, a+b-(c+d)=a-c+(b-d) by intros;ring,ih]
    rcases lt_trichotomy i k with h|h|h
    · rw [if_pos h,if_pos (by omega)]
      have m:=Nat.mul_le_mul_right s (show i+1≤k by omega)
      have eq : coord s ((i+1)*s) k=coord s (i*s) k := by
        unfold coord; simp only [Nat.succ_mul] at *;omega
      rw [eq];ring
    · subst k
      rw [if_neg (by omega),if_pos (by omega)]
      simp only [coord,Nat.succ_mul,min_self,min_eq_right (Nat.le_add_right _ _),
        min_eq_left (Nat.le_add_right _ _)]
      push_cast
      ring
    · rw [if_neg (by omega),if_neg (by omega)]
      have j:=Nat.mul_le_mul_right s (show k+1≤i by omega)
      have eq : coord s ((i+1)*s) k=coord s (i*s) k := by
        unfold coord; simp only [Nat.succ_mul] at *;omega
      rw [eq];ring

theorem bound_val (s m : ℕ) (u : Vec) {M : ℤ}
    (l : ∀ i<m, |u i|≤M) {a b : ℕ} (ab:a≤b) :
    |value s m u b-value s m u a| ≤ M*((↑(min b (m*s)):ℤ)-min a (m*s)) := by
  unfold value
  induction m with
  | zero=>simp [dot]
  | succ k ih=>
    rw [dot,dot,show ∀ a b c d:ℤ, a+b-(c+d)=a-c+(b-d) by intros;ring]
    refine (abs_add_le _ _).trans ?_
    have j:=ih fun i h=>l i (by omega)
    have inc : coord s a k≤coord s b k := by
      unfold coord; rw [Nat.succ_mul];omega
    rw [←sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr inc)]
    have t:=mul_le_mul_of_nonneg_left (l k (by omega)) (sub_nonneg.mpr inc)
    unfold coord at t j ⊢
    linarith only [j,t]

theorem edge_step (s m : ℕ) (u : Vec) {M : ℤ} (pos:0<M)
    (l : ∀ i<m, |u i|≤M) {a b : ℕ} (ab:a+1=b ∨ b+1=a) :
    |value s m u b-value s m u a|≤M := by
  have step (c d : ℕ) (h:c+1=d) : |value s m u d-value s m u c|≤M := by
    apply (bound_val s m u l (a:=c) (b:=d) (by omega)).trans
    have y : (↑(min d (m*s)):ℤ)-↑(min c (m*s))≤1 := by omega
    simpa using mul_le_mul_of_nonneg_left y pos.le
  rcases ab with h|h
  · exact step a b h
  · rw [abs_sub_comm];exact step b a h

end Reentry.Exchange
