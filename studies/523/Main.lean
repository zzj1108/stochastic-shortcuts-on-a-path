import Std
namespace Study523

theorem gap (k a b c : Nat) (x : 2≤b) (y : 2≤c)
    (h : a+b+c≤k) : a+2<k := by omega
theorem oddBound (k b e : Nat) (l : 5≤k) (u : k≤110)
    (p : 4*b≤(110-k)^2) (t : e≤b+2*(110-k)+k) : e≤2971 := by
  have v : ∀ i : Fin 111, 5≤i.val →
      (110-i.val)^2+8*(110-i.val)+4*i.val ≤ 11885 := by decide
  have h := v ⟨k,by omega⟩ l
  change (110-k)^2+8*(110-k)+4*k ≤ 11885 at h
  omega
theorem split (a b e : Nat) (h : e≤2989) (s : a+b=110)
    (u : 56*(a+1)≤3136) (v : 56*(b+1)≤3136) :
    2971 < 5995-e ∧ a=55 ∧ b=55 := by omega

-- audit
#print axioms gap
#print axioms oddBound
#print axioms split
end Study523
