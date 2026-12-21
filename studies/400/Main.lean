import Std
namespace Study400

theorem disjoint (t covered : Nat) (few : t≤8) (cap : covered≤3*t)
    (full : 56≤covered) : False := by omega

theorem fiber {X Y Z : Type} (f : X → Y) (g : X → Z)
    (prod : ∀ x y, ∃ t, f t=f x ∧ g t=g y)
    (x : X) (v : Z) : (∃ y, g y=v) ↔ ∃ t, f t=f x ∧ g t=v := by
  constructor
  · rintro ⟨y,rfl⟩
    exact prod x y
  · rintro ⟨t,_,a⟩
    exact ⟨t,a⟩

theorem dimensions (dim fiberDim punct : Nat) (lo : 2492703≤dim)
    (pin : dim=fiberDim+1540) (lost : fiberDim≤punct+1000*1540) :
    2491163≤fiberDim ∧ 951163≤punct ∧ 2491155+8≤fiberDim := by omega

theorem full (d r e : Nat) (lo : 2491163≤d) (hits : 57*r≤3*e) (near : e<7000000) :
    r≤368421 ∧ (984736+6+18)*10000+25850*r < 7776*d := by omega
theorem puncture (d r e : Nat) (lo : 951163≤d) (hits : 57*r≤3*e)
    (near : e<684001) :
    r≤36000 ∧ (3250+124424+598842+6+3557)*10000+45850*r < 9411*d := by omega

-- The second bad event may be relaxed to the same 2^-18 bound.
theorem simultaneous (total balanced first second good : Nat)
    (ok : total<200*balanced) (a : 262144*first≤total) (b : 262144*second≤total)
    (union : balanced≤good+first+second) :
    total<201*good ∧ total<256*good := by omega

theorem many (good total lower : Nat) (mass : 256*lower≤total)
    (prob : total<256*good) : lower≤good := by omega

-- audit
#print axioms disjoint
#print axioms fiber
#print axioms dimensions
#print axioms full
#print axioms puncture
#print axioms simultaneous
#print axioms many
end Study400
