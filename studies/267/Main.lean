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
