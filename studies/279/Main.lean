import Std
set_option autoImplicit false
namespace Endpoint
theorem complements (a b m : Nat) (sum : a+b=7) (pos : a>0 ∧ a≤b)
    (slots : 2*a*b+m=29) :
    (a=1 ∧ m=17) ∨ (a=2 ∧ m=9) ∨ (a=3 ∧ m=5) := by
  have : (a=1 ∧ b=6) ∨ (a=2 ∧ b=5) ∨ (a=3 ∧ b=4) := by omega
  rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
theorem slope (n c : Nat) (m : c≤1) (h : 17≤6*n+c) : n≥3 := by omega

theorem residualFive (k M n : Nat) (h : k≤3+2*n) (t : M≤3+n) :
    max ((k-2)/2) (M-3)≤n := by omega

theorem incident (a m r b : Nat) (low : a≤5) (many : b=1+7*(7-a))
    (cover : b≤7*r) (line : m+r=8) : m≤5 := by omega

def penalty (r : Nat) := (r-1)*(r-2)/2
theorem triples : ∀ a b c : Fin 10, a.val+b.val+c.val=9 →
    penalty a.val+penalty b.val+penalty c.val≤3 →
    a.val=3 ∧ b.val=3 ∧ c.val=3 := by
  unfold penalty
  decide +kernel

theorem incidence17 (m k p : Nat) (used : m≥3) (rare : k≤1)
    (bound : p≤4*(7-m)+k) : p≤17 := by omega
theorem backup (e : Nat) (energy : e≥40) (n : e≤57) : 57-e≤17 := by omega
theorem paired (e : Nat) (low : e≥24) : 234+49<e+7*38 := by omega

theorem global (P L : Nat) (n : P+L=400) (old : P=400 ∨ P≤166)
    (step : L=234 → 57*33≤8*L) : P=400 ∨ P≤165 := by
  by_cases h : L=234
  · have := step h;omega
  omega
#print axioms complements
#print axioms slope
#print axioms residualFive
#print axioms incident
#print axioms triples
#print axioms incidence17
#print axioms global
end Endpoint

namespace Endpoint
section Geometry
variable {Point Line : Type}
variable (onLine : Point → Line → Prop) (sizes : Line → Fin 10)

-- For an outside direction with at most three missing lines, pad its
-- partition by lines of count zero through that direction, if needed.
def Small (q : Point) : Prop :=
  ∃ a b c : Line, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    onLine q a ∧ onLine q b ∧ onLine q c ∧
    (sizes a).val + (sizes b).val + (sizes c).val = 9

-- Any four distinct lines have total correction at most three.
def Budget : Prop :=
  ∀ a b c d : Line, a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c →
    penalty (sizes a).val + penalty (sizes b).val +
      penalty (sizes c).val + penalty (sizes d).val ≤ 3

theorem pencil (budget : Budget sizes) (fourth : ∀ a b c : Line,
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c)
    {q : Point} (hq : Small onLine sizes q) :
    (∃ a b : Line, a ≠ b ∧ (sizes a).val = 3 ∧ (sizes b).val = 3 ∧
      onLine q a ∧ onLine q b) ∧
    (∀ d, (sizes d).val = 3 → onLine q d) := by
  obtain ⟨a,b,c,ab,ac,bc,ha,hb,hc,h⟩ := hq
  obtain ⟨d,da,db,dc⟩ := fourth a b c
  have bd := budget a b c d ab ac bc da db dc
  obtain ⟨sa,sb,sc⟩ := triples (sizes a) (sizes b) (sizes c) h (by omega)
  refine ⟨⟨a,b,ab,sa,sb,ha,hb⟩, ?_⟩
  intro l sl
  by_cases la : l = a
  · exact la.symm ▸ ha
  by_cases lb : l = b
  · exact lb.symm ▸ hb
  by_cases lc : l = c
  · exact lc.symm ▸ hc
  have lim := budget a b c l ab ac bc la lb lc
  rw [sa,sb,sc,sl] at lim
  exact absurd lim (by decide)

theorem uniqueSmall (budget : Budget sizes)
    (fourth : ∀ a b c : Line, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c)
    (inter : ∀ (a b : Line) (x y : Point), a ≠ b →
      onLine x a → onLine x b → onLine y a → onLine y b → x = y)
    {x y : Point} (hx : Small onLine sizes x) (hy : Small onLine sizes y) : x = y := by
  obtain ⟨a,b,ab,sa,sb,ha,hb⟩ := (pencil onLine sizes budget fourth hx).1
  have allY := (pencil onLine sizes budget fourth hy).2
  exact inter a b x y ab ha hb (allY a sa) (allY b sb)

theorem fourJoins (budget : Budget sizes)
    (fourth : ∀ a b c : Line, ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c)
    (inter : ∀ (a b : Line) (x y : Point), a ≠ b →
      onLine x a → onLine x b → onLine y a → onLine y b → x = y)
    (p : Fin 4 → Point) (w : Fin 4 → Nat)
    (cap : ∀ i, w i ≤ 5)
    (rare : ∀ i, 4 < w i → Small onLine sizes (p i))
    (distinct : ∀ i j, i ≠ j → 4 < w i → 4 < w j → p i ≠ p j) :
    w 0 + w 1 + w 2 + w 3 ≤ 17 := by
  have pair (i j : Fin 4) (ne : i ≠ j) : w i ≤ 4 ∨ w j ≤ 4 := by
    by_cases hi : 4 < w i
    · by_cases hj : 4 < w j
      · exact False.elim (distinct i j ne hi hj
          (uniqueSmall onLine sizes budget fourth inter (rare i hi) (rare j hj)))
      · omega
    · omega
  have := pair 0 1 (by decide)
  have := pair 0 2 (by decide)
  have := pair 0 3 (by decide)
  have := pair 1 2 (by decide)
  have := pair 1 3 (by decide)
  have := pair 2 3 (by decide)
  have := cap 0
  have := cap 1
  have := cap 2
  have := cap 3
  omega
#print axioms uniqueSmall
#print axioms fourJoins
end Geometry
end Endpoint
