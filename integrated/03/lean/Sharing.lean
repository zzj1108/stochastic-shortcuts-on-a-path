import Std
set_option autoImplicit false
namespace Sharing

-- A diameter certificate for either side, valid for any type of endpoint.
-- Instantiate close by distance ≤ d and near by distance ≤ d/2 only
-- when that latter bound is available. The weighted version below uses
-- all three edge weights separately.
def Complete {X : Type} (C : X → X → Prop) (a b c : X) :=
  C a b ∧ C a c ∧ C b c

theorem choose {X : Type} (P Q R C : X → X → Prop)
    (ab : ∀ a b, P a b → C a b)
    (ac : ∀ a c, Q a c → C a c)
    (bc : ∀ b c, R b c → C b c)
    (viaA : ∀ a b c, P a b → Q a c → C b c)
    (viaB : ∀ a b c, P a b → R b c → C a c)
    (viaC : ∀ a b c, Q a c → R b c → C a b)
    (l m n x y z : X)
    (e : P l m ∨ P x y) (f : Q l n ∨ Q x z) (g : R m n ∨ R y z) :
    Complete C l m n ∨ Complete C x y z := by
  have i : ∀ a b c, P a b → Q a c → Complete C a b c :=
    fun a b c h k => ⟨ab _ _ h, ac _ _ k, viaA a b c h k⟩
  have j : ∀ a b c, P a b → R b c → Complete C a b c :=
    fun a b c h k => ⟨ab _ _ h, viaB a b c h k, bc _ _ k⟩
  have t : ∀ a b c, Q a c → R b c → Complete C a b c :=
    fun a b c h k => ⟨viaC a b c h k, ac _ _ h, bc _ _ k⟩
  rcases e with e|e <;> rcases f with f|f
  · exact Or.inl (i _ _ _ e f)
  · rcases g with g|g
    · exact Or.inl (j _ _ _ e g)
    · exact Or.inr (t _ _ _ f g)
  · rcases g with g|g
    · exact Or.inl (t _ _ _ f g)
    · exact Or.inr (j _ _ _ e g)
  · exact Or.inr (i _ _ _ e f)

-- An additive distance bound, with no Archimedean hypothesis.
theorem diameter {X W : Type} [LE W] [Add W] (dist : X → X → W)
    (tr : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (sy : ∀ a b, dist a b = dist b a)
    (le : ∀ a b c : W, a ≤ b → b ≤ c → a ≤ c)
    (add : ∀ a b c d : W, a ≤ b → c ≤ d → a+c ≤ b+d)
    (u v w d : W) (hu : u ≤ d) (hv : v ≤ d) (hw : w ≤ d)
    (uv : u+v ≤ d) (uw : u+w ≤ d) (vw : v+w ≤ d)
    (l m n x y z : X)
    (e : dist l m ≤ u ∨ dist x y ≤ u)
    (f : dist l n ≤ v ∨ dist x z ≤ v)
    (g : dist m n ≤ w ∨ dist y z ≤ w) :
    Complete (fun a b => dist a b ≤ d) l m n ∨
    Complete (fun a b => dist a b ≤ d) x y z := by
  apply choose (fun a b => dist a b ≤ u) (fun a b => dist a b ≤ v)
    (fun a b => dist a b ≤ w) (fun a b => dist a b ≤ d)
    _ _ _ _ _ _ l m n x y z e f g
  · exact fun _ _ h => le _ _ _ h hu
  · exact fun _ _ h => le _ _ _ h hv
  · exact fun _ _ h => le _ _ _ h hw
  · intro a b c h k
    have h' : dist b a ≤ u := by rw [sy b a]; exact h
    exact le _ _ _ (tr b a c) (le _ _ _ (add _ _ _ _ h' k) uv)
  · intro a b c h k
    exact le _ _ _ (tr a b c) (le _ _ _ (add _ _ _ _ h k) uw)
  · intro a b c h k
    have k' : dist c b ≤ w := by rw [sy c b]; exact k
    exact le _ _ _ (tr a c b) (le _ _ _ (add _ _ _ _ h k') vw)

-- Common denominator N for sigma/p, d/p, p. Equivalent after
-- multiplying 3*(2*sigma+d)/p - 1/50 + 5600*p ≤ -1/200 by 200*N.
theorem margin (s t p N : Int) (hs : 500*s ≤ N)
    (ht : 20000*t ≤ N) (hp : 10000000000*p ≤ N) (hn : 0 ≤ N) :
    600*(2*s+t) - 4*N + 1120000*p ≤ -N := by omega

#print axioms choose
#print axioms diameter
#print axioms margin
end Sharing
