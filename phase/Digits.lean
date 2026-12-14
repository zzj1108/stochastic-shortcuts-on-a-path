import Packed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Packed
open Finset

variable {n b i w : Nat} {f g : Nat → Nat}

theorem pack_congr (h : ∀ j, j<n → f j=g j) : pack b n f=pack b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (by omega),ih (f:=fun i=>f (i+1)) (g:=fun i=>g (i+1))
      (fun j u=>h _ (by omega))]

theorem pack_add (b n : Nat) (f g : Nat → Nat) :
    pack b n (fun i=>f i+g i)=pack b n f+pack b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,pack,ih (fun i=>f (i+1)) (fun i=>g (i+1))]
    ring

theorem pack_mul (b n : Nat) (f : Nat → Nat) (k : Nat) :
    pack b n (fun i=>f i*k)=pack b n f*k := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,ih (fun i=>f (i+1))]
    ring

theorem pack_lt (p : ∀ j, j<n → f j<b) : pack b n f<b^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (f:=fun i=>f (i+1)) (fun i g=> p _ (by omega))
    rw [pack,pow_succ']
    have q := p 0 (by omega)
    nlinarith only [q, Nat.mul_le_mul_left b (show pack b n (fun i=>f (i+1))+1≤b^n from h)]

theorem getDigit (p : ∀ j, j<n → f j<b) (a : i<n) :
    pack b n f / b^i % b=f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h := p 0 (by omega)
    rw [pack]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt h,zero_add]
      exact ih (f:=fun i=>f (i+1)) (fun i g => p _ (by omega)) (by omega)

theorem pack_and (p : ∀ j, j<n → f j<2^w) (q : ∀ j, j<n → g j<2^w) :
    (pack (2^w) n f &&& pack (2^w) n g)=pack (2^w) n (fun i=>f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    let F := pack (2^w) (n+1) f
    let G := pack (2^w) (n+1) g
    have a := p 0 (by omega); have d := q 0 (by omega)
    have u := ih (f:=fun i=>f (i+1)) (g:=fun i=>g (i+1))
      (fun i z=>p _ (by omega)) (fun i z=>q _ (by omega))
    change (F &&& G)=_
    rw [←Nat.mod_add_div (F &&& G) (2^w),Nat.and_mod_two_pow,Nat.and_div_two_pow]
    unfold F G
    rw [pack,pack,pack,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt d,Nat.add_mul_div_left _ _ (by positivity),
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt a,Nat.div_eq_of_lt d,zero_add,zero_add,u]

theorem pack_mod (b n : Nat) (f : Nat → Nat) (k : Nat) (hb : b%k=1) :
    pack b n f % k=(∑ j∈range n,f j)%k := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,sum_range_succ',Nat.add_comm _ (f 0),Nat.add_mod,Nat.mul_mod,hb,one_mul,
      Nat.mod_mod,ih,←Nat.add_mod]

end Packed
