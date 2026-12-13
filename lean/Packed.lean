import SmallCheck
set_option autoImplicit false
namespace Shortcuts.Cert
/-- A rectangular table stored as base-2^width digits. -/
def pack (width : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^width*pack width f n+f n

theorem pack_congr {w n : Nat} {f g : Nat → Nat} (h : ∀ i,i<n → f i=g i) :
    pack w f n=pack w g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack,ih (fun i hi=>h i (by omega)),h n (by omega)]
theorem pack_add (w n : Nat) (f g : Nat → Nat) :
    pack w (fun i=>f i+g i) n=pack w f n+pack w g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack,ih,Nat.mul_add];omega
theorem pack_scale (w n c : Nat) (f : Nat → Nat) :
    pack w (fun i=>c*f i) n=c*pack w f n := by
  induction n with
  | zero => simp [pack]
  | succ n ih => simp only [pack,ih,Nat.mul_add];ac_rfl
theorem pack_sub (w n : Nat) (f g : Nat → Nat) (h : ∀ i,i<n → g i≤f i) :
    pack w (fun i=>f i-g i) n=pack w f n-pack w g n := by
  have plus := pack_add w n (fun i=>f i-g i) g
  have eq := pack_congr (w:=w) (n:=n) (f:=fun i=>f i-g i+g i) (g:=f) (fun i hi=>Nat.sub_add_cancel (h i hi))
  omega

private theorem append_and (w u v a b : Nat) (ha : a<2^w) (hb : b<2^w) :
    (2^w*u+a) &&& (2^w*v+b)=2^w*(u &&& v)+(a &&& b) := by
  have sm : a &&& b≤a := Nat.and_le_left
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_two_pow_mul_add _ ha,Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ (by omega : a &&& b<2^w)]
  by_cases h : j<w <;> simp [h,Nat.testBit_and]
theorem pack_and (w n : Nat) (f g : Nat → Nat)
    (hf : ∀ i,i<n → f i<2^w) (hg : ∀ i,i<n → g i<2^w) :
    pack w f n &&& pack w g n=pack w (fun i=>f i &&& g i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack,append_and w _ _ _ _ (hf n (by omega)) (hg n (by omega)),
      ih (fun i hi=>hf i (by omega)) (fun i hi=>hg i (by omega))]
theorem pack_lt (w n : Nat) (f : Nat → Nat) (h : ∀ i,i<n → f i<2^w) :
    pack w f n<2^(w*n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have small:=h n (by omega)
    have z:=Nat.mul_le_mul_left (2^w) (ih (fun i hi=>h i (by omega)))
    rw [Nat.mul_succ] at z
    rw [pack,Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(w*n))]
    omega

theorem pack_mod (w n : Nat) (f : Nat → Nat) (m : Nat) (h : 2^w%m=1%m) :
    pack w f n % m=prefixSum n f % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pack,prefixSum]
    rw [Nat.add_mod,Nat.mul_mod,h,ih,←Nat.mul_mod,Nat.one_mul,←Nat.add_mod]

end Shortcuts.Cert
