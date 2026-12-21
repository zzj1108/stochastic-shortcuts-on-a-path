import Std
namespace Study379

theorem budget (s w m r a d b j delta : Nat)
    (lo : s+110≤w) (hi : m≤111) (size : w+j=m+r)
    (d0 : 2*r≤a) (loss : a+delta≤d+2*j) (u : d≤2*b) (v : b≤s) :
    110≤m ∧ delta≤2 ∧ s≤b+1 ∧ w≤s+111 ∧
    (m=110 → delta=0 ∧ b=s ∧ a=2*r ∧ w=s+110) := by omega

theorem bigStar (s w b t delta : Nat)
    (dim : 6≤s) (size : w≤s+111) (low : s≤b+1)
    (damage : t≤delta+1) (small : delta≤2)
    (distance : 110+(b-5)+27≤w+t) : False := by omega

theorem triple (s w : Nat) (dim : 6≤s) (size : w=s+110)
    (distance : 114+(s-6)+3≤w) : False := by omega

theorem last (r m t : Nat) (eq : m=110) (n : r≤50)
    (count : 51*(m-r)≤t) (small : t≤3020) : False := by omega

-- audit
#print axioms budget
#print axioms bigStar
#print axioms triple
#print axioms last
end Study379
