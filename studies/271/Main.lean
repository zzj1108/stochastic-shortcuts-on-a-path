import Std
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Load

theorem otherRay (p M allowed : Nat) (m : M≤7) (free : allowed+M=7)
    (t : p≤8*allowed) : p≤8*(7-M) := by omega

theorem lowerSeven (r e b pairs : Nat) (line : 7*r+b≤e)
    (sum : 11*(8-r)≤pairs+2*b) (bound : pairs≤21) :
    7*r + (11*(8-r)-20)/2 ≤ e := by omega

theorem pairCost (i : Nat) : 4*i ≤ i*(i-1)+6 := by
  by_cases p : i<5
  · have h : ∀ x : Fin 5, 4*x.val≤x.val*(x.val-1)+6 := by decide
    exact h ⟨i,p⟩
  have h := Nat.mul_le_mul_left i (show 4≤i-1 by omega)
  rw [Nat.mul_comm];omega

theorem sumCost (xs : List Nat) :
    4*xs.sum ≤ (xs.map (fun i => i*(i-1))).sum+6*xs.length := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    have p := pairCost a
    simp only [List.sum_cons,List.map_cons,List.length_cons,Nat.mul_add] at *
    omega

theorem lowerEight (xs : List Nat) (c e : Nat)
    (n : xs.length=e) (s : xs.sum=8*c)
    (t : (xs.map (fun i => i*(i-1))).sum=c*(c-1)) :
    (c*(33-c)+5)/6 ≤ e := by
  have h := sumCost xs
  rw [s,n,t,Nat.mul_sub] at h
  rw [Nat.mul_sub]
  have sq : c≤c*c := by
    cases c with
    | zero => simp
    | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem ceiling (a b e : Nat) (pos : 0<b) (h : a≤e*b) :
    (a+b-1)/b≤e := by
  have g : a+b-1 < (e+1)*b := by rw [Nat.add_mul,Nat.one_mul];omega
  have z := (Nat.div_lt_iff_lt_mul pos).mpr g
  omega

theorem threeExtra (k extra : Nat) (h : k≤1+extra) : k-1≤extra := by omega
theorem fourExtra (k extra : Nat) (h : k≤2+extra) : k-2≤extra := by omega
theorem tripleExtra (k M extra : Nat) (h : k≤2+2*extra) (p : M≤2+extra) :
    max ((k-1)/2) (M-2) ≤ extra := by omega
theorem collinearExtra (k M extra : Nat) (h : k≤3*extra) (p : M≤extra) :
    max ((k+2)/3) M ≤ extra := by omega

theorem residual (D E e p n actual : Nat) (h : p+D≤E)
    (tot : n*E=actual+n*e+n*p) : n*(D-e)≤actual := by
  have a := Nat.mul_le_mul_left n h
  rw [Nat.mul_add] at a
  rw [Nat.mul_sub];omega

-- Count each plane incidence with a multiple point only once.
theorem jointly (N v w vm wm m : Nat)
    (a : N≤v+vm) (b : N≤w+wm) (h : vm+wm≤8*m) :
    N-v + (N-w)≤8*m := by omega
theorem insufficient (N v w vm wm m upper : Nat)
    (a : N≤v+vm) (b : N≤w+wm) (h : vm+wm≤8*m) (c : m≤upper)
    (rejected : 8*upper < N-v + (N-w)) : False := by
  have := jointly N v w vm wm m a b h
  omega
#print axioms otherRay
#print axioms lowerSeven
#print axioms lowerEight
#print axioms ceiling
#print axioms tripleExtra
#print axioms collinearExtra
#print axioms residual
#print axioms insufficient
end Load

namespace Bundles
theorem nine (q triples singles odd outside inside : Nat)
    (coverage : q≤38) (base : 36+triples≤q) (tan : singles=3*triples)
    (parity : 48≤7*singles+5*triples) (size : odd=singles+triples)
    (external : outside≤10) (internal : inside≤10)
    (pairs : 2*(outside+inside)=odd*(odd-1)) : False := by
  have n : odd=8 := by omega
  rw [n] at pairs
  omega

theorem pairAtExterior (m : Nat) (a : m=1 ∨ m=3 ∨ m=5) :
    2*(m*(m-1)) ≤ 10*(m-1) := by rcases a with rfl|rfl|rfl <;> decide
theorem pairAtInterior (p : Nat) (a : p=0 ∨ p=1) :
    6+4*p ≤ 10 := by omega
theorem ten (q triples four singles odd : Nat)
    (base : 35+triples+3*four≤q) (cost : q≤39)
    (cover : 10≤3*triples+4*four)
    (tan : 10+singles=3*triples+8*four) (size : odd=singles+triples)
    (parity : 8*odd ≤ 10+odd*(odd-1)) : False := by
  have n : odd=6 := by omega
  rw [n] at parity
  omega

theorem tails (p t n cheap actual : Nat)
    (pos : 1≤t) (c : cheap≤t-1) (v : cheap≤n)
    (bound : actual≤cheap*p+(n-cheap)*min p 18) :
    actual+(n+1-t)*(p-18)≤n*p := by
  by_cases g : n<t
  · have z : n+1-t=0 := by omega
    rw [z,Nat.zero_mul,Nat.add_zero]
    have a := Nat.mul_le_mul_left (n-cheap) (Nat.min_le_left p 18)
    rw [Nat.sub_mul n cheap p] at a
    have := Nat.mul_le_mul_right p v
    omega
  rw [show n+1-t=n-t+1 by omega]
  by_cases h : p≤18
  · rw [Nat.sub_eq_zero_of_le h,Nat.mul_zero]
    rw [Nat.min_eq_left h,Nat.sub_mul] at bound
    have := Nat.mul_le_mul_right p v
    omega
  rw [Nat.min_eq_right (by omega : 18≤p),Nat.sub_mul] at bound
  have k := Nat.mul_le_mul_right (p-18) (show n-t+1≤n-cheap by omega)
  rw [Nat.sub_mul,Nat.mul_sub n,Nat.mul_sub cheap] at k
  have m := Nat.mul_le_mul_right p v
  have u := Nat.mul_le_mul_right 18 v
  have f := Nat.mul_le_mul_left cheap (show 18≤p by omega)
  have j := Nat.mul_le_mul_left n (show 18≤p by omega)
  have b := Nat.mul_le_mul_right (p-18) v
  rw [Nat.mul_sub,Nat.mul_sub] at b
  omega

theorem global (P L : Nat) (eq : P+L=400) (old : P=400 ∨ P≤184)
    (plane : 216≤L → L≤218 → 57*(L-212)≤8*(8*L-1710)) :
    P=400 ∨ P≤181 := by
  by_cases g : 216≤L ∧ L≤218
  · have := plane g.1 g.2
    omega
  omega
#print axioms nine
#print axioms pairAtExterior
#print axioms pairAtInterior
#print axioms ten
#print axioms tails
#print axioms global
end Bundles
