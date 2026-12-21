import Std
namespace Study350
def Covers {α β : Type} (hit : α → β → Prop) (chosen : α → Prop)
    (c : β) : Prop := ∃ y, chosen y ∧ hit y c
def Compatible {α β : Type} (hit : α → β → Prop) (y z : α) : Prop :=
  ∀ c, hit y c → ¬hit z c
def Extends {α β : Type} (hit : α → β → Prop)
    (chosen live full : α → Prop) : Prop :=
  (∀ x, chosen x → full x) ∧
  (∀ x, full x → ¬chosen x → live x) ∧
  (∀ c, Covers hit full c) ∧
  (∀ x y c, full x → full y → hit x c → hit y c → x = y)

theorem coverStep {α β : Type} (hit : α → β → Prop)
    (chosen live full : α → Prop) (c : β)
    (ext : Extends hit chosen live full) (free : ¬Covers hit chosen c) :
    ∃ y, live y ∧ hit y c ∧ full y ∧
      Extends hit (fun x => chosen x ∨ x = y)
        (fun x => live x ∧ Compatible hit x y) full := by
  obtain ⟨sub, inside, covers, unique⟩ := ext
  obtain ⟨y, fy, hy⟩ := covers c
  refine ⟨y, inside y fy (fun a => free ⟨y, a, hy⟩), hy, fy, ?_, ?_, covers, unique⟩
  · intro x h
    rcases h with h|h
    · exact sub x h
    · exact h.symm ▸ fy
  · intro x fx hn
    refine ⟨inside x fx (fun a => hn (Or.inl a)), ?_⟩
    intro b hx hb
    exact hn (Or.inr (unique x y b fx fy hx hb))

theorem noCandidate {α β : Type} (hit : α → β → Prop)
    (chosen live full : α → Prop) (c : β)
    (free : ¬Covers hit chosen c) (empty : ¬Covers hit live c) :
    ¬Extends hit chosen live full := by
  intro h
  obtain ⟨y,hy,hc,_⟩ := coverStep hit chosen live full c h free
  exact empty ⟨y,hy,hc⟩

theorem noTwo (x y : Nat) (n : x+y=56) (p : x ≤ 27) (q : y ≤ 27) : False := by omega
theorem twoCosets (x y z w : Nat) (n : x+y+z+w=56)
    (a : x≤19) (b : y≤19) (c : z≤19) (d : w≤19) :
    18 ≤ x+y ∧ x+y ≤ 38 := by omega
theorem absent (x y z : Nat) (n : x+y+z=56)
    (a : x≤19) (b : y≤19) (c : z≤19) :
    (x=18 ∧ y=19 ∧ z=19) ∨ (x=19 ∧ y=18 ∧ z=19) ∨
    (x=19 ∧ y=19 ∧ z=18) := by omega
theorem side (k : Nat) (h : 18 ≤ k ∧ k ≤ 38) (m : k%3=1) :
    k=19 ∨ k=22 ∨ k=25 ∨ k=28 ∨ k=31 ∨ k=34 ∨ k=37 := by omega
theorem branch (n e d f : Nat) (total : n+e+d+f=55)
    (a : n+1 ≤ 19) (b : e ≤ 19) (c : d ≤ 19) (g : f ≤ 19)
    (m : (d+f)%3=1) :
    n ≤ 18 ∧ 19 ≤ d+f ∧ d+f ≤ 37 ∧ 18 ≤ n+e ∧ n+e ≤ 36 ∧ (n+e)%3=0 := by omega
theorem remaining (i : Nat) (list : i=3 ∨ i=4 ∨ i=5 ∨ i=8 ∨ i=9)
    (a : i≠3) (b : i≠4) : i=5 ∨ i=8 ∨ i=9 := by omega
theorem quotient (s x y : Nat) (many : 40 ≤ s) (a : x ≤ 19)
    (b : y ≤ 19) (routes : s-1 ≤ x+y) : False := by omega
theorem supports (x y z w : Nat) (n : x+y+z+w = 56) :
    14 ≤ x ∨ 14 ≤ y ∨ 14 ≤ z ∨ 14 ≤ w := by omega
#print axioms coverStep
#print axioms noCandidate
#print axioms noTwo
#print axioms twoCosets
#print axioms absent
#print axioms side
#print axioms branch
#print axioms remaining
#print axioms quotient
#print axioms supports
end Study350
