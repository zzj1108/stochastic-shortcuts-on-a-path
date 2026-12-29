import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S763
theorem sumBound (L : List (Nat × Nat)) (R a b : Nat)
    (p : (L.map Prod.fst).sum ≤ a)
    (q : (L.map Prod.snd).sum ≤ b) (h : a+b ≤ R) :
    (L.map (fun x => x.1+x.2)).sum ≤ R := by
  have eq : (L.map (fun x => x.1+x.2)).sum =
      (L.map Prod.fst).sum+(L.map Prod.snd).sum := by
    clear p q
    induction L with
    | nil => rfl
    | cons t ts ih => simp only [List.map_cons,List.sum_cons]; omega
  omega
#print axioms sumBound
end S763
