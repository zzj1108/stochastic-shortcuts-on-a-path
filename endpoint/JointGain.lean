import JointGeometry
import SpanRanks
set_option autoImplicit false
namespace Shortcuts

private theorem sumAdd {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x+g x)).sum=(l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem total_conservation {n : Nat} (a b : Fin n → Fin n → Nat)
    (f g : Nat → Nat → Nat)
    (h : ∀ x y, (if x<y then a x y else 0)+f x.val y.val =
                (if x<y then b x y else 0)+g x.val y.val) :
    total a + prefixSum n (fun x => prefixSum n (f x)) =
    total b + prefixSum n (fun x => prefixSum n (g x)) := by
  let build (d : Fin n → Fin n → Nat) (u : Nat → Nat → Nat) :=
    ((List.finRange n).map fun x =>
      ((List.finRange n).map fun y => (if x<y then d x y else 0)+u x.val y.val).sum).sum
  have expand (d : Fin n → Fin n → Nat) (u : Nat → Nat → Nat) :
      build d u = total d + prefixSum n (fun x => prefixSum n (u x)) := by
    unfold build total
    simp only [sumAdd]
    congr 1
    have inner (x : Fin n) := fin_to_prefix n (u x.val)
    simp only [inner]
    exact fin_to_prefix n (fun x => prefixSum n (u x))
  rw [←expand a f,←expand b g]
  simp only [build,h]

theorem prefix_less (n a : Nat) : prefixSum n (fun i => if i<a then 1 else 0)=min n a := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => simp only [prefixSum,ih]; split <;> omega

theorem prefix_ge (n a : Nat) : prefixSum n (fun i => if a≤i then 1 else 0)=n-a := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => simp only [prefixSum,ih]; split <;> omega

theorem prefix_between (n a b : Nat) :
    prefixSum n (fun i => if a<i ∧ i≤b then 1 else 0)=min n (b+1)-(a+1) := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => simp only [prefixSum,ih]; split <;> omega

private theorem rectangle {n : Nat} (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q] :
    prefixSum n (fun x => prefixSum n (fun y => if P x ∧ Q y then 1 else 0)) =
    prefixSum n (fun x => if P x then 1 else 0) * prefixSum n (fun y => if Q y then 1 else 0) := by
  let C := prefixSum n (fun y => if Q y then 1 else 0)
  have row (x : Nat) : prefixSum n (fun y => if P x ∧ Q y then 1 else 0) =
      C*(if P x then 1 else 0) := by
    by_cases hx : P x <;> simp [hx,C,prefix_const]
  simp only [row]
  rw [prefix_scale,Nat.mul_comm]

theorem joint_difference {n l m : Nat} (hn : n=2*(l+m+1)) (hm : 0<m) :
    let q := central l m hn
    let u := shorter l m hn
    let v := mirrorShort l m hn
    (profile u v).joint + (l+1)*(l+1) = (profile q u).joint + m*(l+1) := by
  let q := central l m hn
  let u := shorter l m hn
  let v := mirrorShort l m hn
  let d₀ := relax (relax pathDist q.1 q.2) u.1 u.2
  let d₁ := relax (relax pathDist u.1 u.2) v.1 v.2
  let b := l+2*m+1
  have eq := total_conservation d₀ d₁
    (fun x y => if x≤l ∧ b≤y then 1 else 0)
    (fun x y => if (l<x ∧ x≤l+m) ∧ b≤y then 1 else 0)
    (fun x y => by simpa only [and_assoc] using central_pair_count hn hm x y)
  rw [rectangle (fun x => x≤l) (fun y => b≤y),
      rectangle (fun x => l<x ∧ x≤l+m) (fun y => b≤y),prefix_ge,prefix_between] at eq
  have countL : prefixSum n (fun x => if x≤l then 1 else 0)=l+1 := by
    rw [show (fun x : Nat => if x≤l then 1 else 0)=(fun x => if x<l+1 then 1 else 0) by
      funext x; split <;> split <;> omega, prefix_less]
    omega
  rw [countL, show n-b=l+1 by dsimp [b]; omega,
      show min n (l+m+1)-(l+1)=m by omega] at eq
  have cheap (e f : Chord n) :
      total (relax (relax pathDist e.1 e.2) f.1 f.2) ≤ total (@pathDist n) := by
    have hb := totalShift (relax (relax pathDist e.1 e.2) f.1 f.2) pathDist 0
      (fun x y => by
        have i : relax (relax pathDist e.1 e.2) f.1 f.2 x y ≤ relax pathDist e.1 e.2 x y := Nat.min_le_left _ _
        have j : relax pathDist e.1 e.2 x y ≤ pathDist x y := Nat.min_le_left _ _
        omega)
    simpa using hb
  have h₀ : total d₀≤total (@pathDist n) := cheap q u
  have h₁ : total d₁≤total (@pathDist n) := cheap u v
  change (total (@pathDist n)-total d₁)+ _ = (total (@pathDist n)-total d₀)+_
  omega

#print axioms joint_difference
end Shortcuts
