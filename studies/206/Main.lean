import Std
set_option maxHeartbeats 40000000
def allowed (t : Nat) :=
 let p := t/343
 let q := t/49%7
 let r := t/7%7
 let s := t%7
 let z := ((p+7-s)^2+4*q*r)%7
 [3,5,6].contains z && (p*s+147-(q+4)*(r+6))%7 != 0
theorem parameterCount : ((List.range 2401).filter allowed).length = 721 := by decide +kernel
theorem injection (xs ys : List Nat) (h : xs.Nodup) (incl : ∀ i ∈ xs, i ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    have u := incl x (by simp)
    have t := ih (ys.erase x) b (by
      intro i hi
      have n : i ≠ x := by intro e; subst i; contradiction
      exact (List.mem_erase_of_ne n).mpr (incl _ (by simp [hi])))
    rw [List.length_erase_of_mem u] at t
    have pos : 0 < ys.length := List.length_pos_of_mem u
    simp; omega
theorem noMatching (S T : List Nat) (f : Nat → Nat)
    (hit : ∀ x ∈ S, f x ∈ T) (small : T.length < S.length) :
    ¬ (S.map f).Nodup := by
  intro h
  have a := injection _ T h (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact hit _ hx)
  rw [List.length_map] at a
  omega
#print axioms parameterCount
#print axioms noMatching
