import Reflection
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace PathLaw
open Shortcuts

def stripe (w p i : Nat) := if i<p-w then 0 else if i<p+w+1 then 1 else 0
def marks (w l m i : Nat) := stripe w l i + stripe w (l+m) i + stripe w (l+2*m) i
def mask (w l m x y : Nat) := marks w l m x + marks w l m y + stripe w (x+m) y

theorem ps_mono {f g : Nat → Nat} (n : Nat) (h : ∀ i, i<n → f i ≤ g i) :
    prefixSum n f ≤ prefixSum n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [prefixSum,prefixSum]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem stripe_cost (n w p : Nat) : prefixSum n (stripe w p)≤2*w+1 := by
  let f (u i : Nat) := if i<u then 1 else 0
  have e : prefixSum n (stripe w p)+prefixSum n (f (p-w))=prefixSum n (f (p+w+1)) := by
    rw [←prefix_plus]; apply prefix_ext;intro i _
    unfold stripe f;(repeat' split) <;> omega
  unfold f at e
  rw [prefix_less,prefix_less] at e
  omega

theorem mask_cost (n w l m : Nat) :
    prefixSum n (fun x => prefixSum n (mask w l m x)) ≤ 7*n*(2*w+1) := by
  have a : prefixSum n (marks w l m)≤3*(2*w+1) := by
    unfold marks
    simp only [prefix_plus]
    have := stripe_cost n w l
    have := stripe_cost n w (l+m)
    have := stripe_cost n w (l+2*m)
    omega
  have h : prefixSum n (fun x => prefixSum n (stripe w (x+m)))≤n*(2*w+1) :=
    Nat.le_trans (ps_mono n (g:=fun _=>2*w+1) (fun x _=>stripe_cost n w (x+m)))
       (Nat.le_of_eq (prefix_const _ _))
  have b := Nat.mul_le_mul_left n a
  rw [show n*(3*(2*w+1))=3*(n*(2*w+1)) by ac_rfl] at b
  unfold mask
  simp only [prefix_plus,prefix_const,prefix_scale]
  rw [show 7*n*(2*w+1)=7*(n*(2*w+1)) by ac_rfl]
  omega

/-- A uniform error on a set covered by seven width-w strips. -/
theorem grid_bound {n w l m K : Nat} (f g : Nat → Nat → Nat)
    (h : ∀ i j, i<n → j<n → f i j≤g i j+K*mask w l m i j) :
    prefixSum n (fun i=>prefixSum n (f i)) ≤
      prefixSum n (fun i=>prefixSum n (g i)) + K*(7*n*(2*w+1)) := by
  have v : prefixSum n (fun i=>prefixSum n (f i)) ≤
      prefixSum n (fun i=>prefixSum n (fun j=>g i j+K*mask w l m i j)) :=
    ps_mono _ (fun i hi => ps_mono _ (fun j hj => h i j hi hj))
  simp only [prefix_plus,prefix_scale] at v
  exact Nat.le_trans v (Nat.add_le_add_left (Nat.mul_le_mul_left K (mask_cost n w l m)) _)
#print axioms grid_bound
end PathLaw
