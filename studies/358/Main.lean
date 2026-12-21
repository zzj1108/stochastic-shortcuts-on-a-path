import Std
namespace Study358

theorem equalLabel {U T : Type} (adj : U → U → Prop) (p : U → T)
    (d : U → U → Nat)
    (silent : ∀ x y, adj x y → (p x=p y ↔ d x y=0))
    (turn : ∀ x y z, adj x y → adj y z → p x=p z →
        d x y ≠ 0 → d y z ≠ 0 → d x y=d y z)
    (x y z : U) (a : adj x y) (b : adj y z) (h : p x=p z) :
    d x y = d y z := by
  by_cases g : p x=p y
  · rw [(silent x y a).mp g,(silent y z b).mp (g.symm.trans h)]
  · exact turn x y z a b h (fun e => g ((silent x y a).mpr e))
      (fun e => g (h.trans ((silent y z b).mpr e).symm))

theorem uniqueMiddle {V T : Type} (lab : V → T) (comp : T → T → T)
    (via : V → V → V → Prop) (dir : V → V → T)
    (geometry : ∀ x y t z u, x ≠ y → via x z y → via x u y →
      comp (dir x z) (dir z y)=t → comp (dir x u) (dir u y)=t → z=u)
    (path : ∀ x z y, via x z y →
      comp (dir x z) (dir z y) = comp (lab x) (lab y))
    (x y z u : V) (d : x ≠ y) (p : via x z y) (q : via x u y) : z=u :=
  geometry x y _ z u d p q (path x z y p) (path x u y q)

theorem evenPair (x y : Nat) (a b : Bool) (ha : a ≠ false) (hb : b ≠ false)
    (h : (if a then x%2 else 0)=0 ∧ (if b then y%2 else 0)=0) :
    x%2=0 ∧ y%2=0 := by
  cases a <;> cases b <;> simp_all
theorem exclude (r m : Nat) (low : 4≤r) (ev : r%2=0)
    (planes : r=4 → m ≤ 15) (quot : r=4 → m=3250 ∨ m=5)
    (cyc : r=4 → m=5 → False) : 6≤r := by
  by_cases h : r=4
  · have := planes h
    rcases quot h with q|q
    · omega
    · exact (cyc h q).elim
  · omega

-- audit
#print axioms equalLabel
#print axioms uniqueMiddle
#print axioms evenPair
#print axioms exclude
end Study358
