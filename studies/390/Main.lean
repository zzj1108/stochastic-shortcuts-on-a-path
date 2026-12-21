import Std
namespace Study390

theorem matchInj {X : Type} (P : X → X → Prop)
    (uniq : ∀ a b c, P a c → P b c → a=b)
    (f : X → X) (ok : ∀ a, P a (f a)) (a b : X)
    (h : f a=f b) : a=b := by
  exact uniq a b (f b) (h ▸ ok a) (ok b)

theorem records {X Y : Type} (edge : X → Y) (inj : ∀ a b, edge a=edge b → a=b)
    (A B : X → Prop) (dis : ∀ e, A e → B e → False)
    (a b : X) (i : A a) (j : B b) : edge a ≠ edge b := by
  intro h
  have k := inj a b h
  exact dis b (k ▸ i) j

theorem survive (gone left right paths : Nat) (l : left≤gone)
    (r : right≤gone) (p : 54≤paths+left+right) :
    (gone=8 → 38≤paths) ∧ (gone=7 → 40≤paths) := by omega

theorem counts : 1+2+54*3=165 ∧ 57*56/2*56=89376 := by decide

-- audit
#print axioms matchInj
#print axioms records
#print axioms survive
#print axioms counts
end Study390
