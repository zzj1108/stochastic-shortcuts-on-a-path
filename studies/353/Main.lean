import Std
namespace Study353

-- Expansion of AS+SA+DA+AD^t+B with S=AD+D^t A and A^2=A+J.
theorem expansion (ad da atd tda ada ata b jd tj : Bool)
    (latin : ((ad ^^ jd ^^ ata) ^^ (ada ^^ tda ^^ tj) ^^ da ^^ atd ^^ b) = false) :
    (b ^^ ad ^^ atd ^^ da ^^ tda ^^ ada ^^ ata) = (jd ^^ tj) := by
  have hh : ((b ^^ ad ^^ atd ^^ da ^^ tda ^^ ada ^^ ata) ^^ (jd ^^ tj)) = false := by
    rw [← latin]
    simp only [Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
  have cancel : ∀ a b : Bool, (a ^^ b) = false → a=b := by decide
  exact cancel _ _ hh

theorem flipCycle (a b c d e : Bool) :
    ((!a) ^^ (!b) ^^ (!c) ^^ (!d) ^^ (!e)) = !(a ^^ b ^^ c ^^ d ^^ e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem rowBit (a b c i j k : Bool)
    (pair : (a ^^ b) = (i ^^ j)) (next : (b ^^ c) = (j ^^ k)) :
    (a ^^ i) = (c ^^ k) := by
  cases a <;> cases b <;> cases c <;> cases i <;> cases j <;> cases k <;> simp_all

-- The incidence moments for the support of a binary fixed vector of A.
theorem weightIdentity (s one two inside total : Nat)
    (first : one = 57*s) (second : two+inside = 56*s+s*s)
    (parts : total+2*one = two+inside) :
    total+58*s=s*s := by omega

-- Each entry of the closed neighborhood stores d and k.
-- k=1 only for a selected edge from the center. At the center k=0.
structure Entry where
  d : Nat
  k : Nat
  bit : k ≤ 1
  sub : k ≤ d

def mass (r : Entry) := r.d-r.k
def charge (r : Entry) := (r.d-2)*mass r
def ok (a : Nat) (r : Entry) := r.d=0 ∨ a ≤ r.d

theorem chargeBound (a : Nat) (L : List Entry) (h : ∀ r ∈ L, ok a r) :
    (a-2)*(L.map mass).sum ≤ (L.map charge).sum := by
  induction L with
  | nil => simp
  | cons r L ih =>
    have step : (a-2)*mass r ≤ charge r := by
      rcases h r (by simp) with hz|hl
      · simp [charge, mass, hz]
      · exact Nat.mul_le_mul_right _ (by omega)
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add step (ih (fun q hq => h q (by simp [hq])))

theorem rigid (L : List Entry) (z : (L.map charge).sum=0) :
    ∀ r ∈ L, r.d ≤ 2 := by
  induction L with
  | nil => simp
  | cons r L ih =>
    simp only [List.map_cons,List.sum_cons] at z
    have q : charge r=0 := by omega
    have hr : r.d ≤ 2 := by
      have := r.bit
      rcases Nat.mul_eq_zero.mp q with a|a
      · omega
      · unfold mass at a
        omega
    intro u hu
    rcases List.mem_cons.mp hu with rfl|m
    · exact hr
    · exact ih (by omega) u m

theorem localBound (a s total : Nat) (L : List Entry) (ha : 2 ≤ a)
    (pos : 0<s) (h : ∀ r ∈ L, ok a r) (weight : (L.map mass).sum=s)
    (id : total+58*s=s*s) (part : (L.map charge).sum ≤ total) :
    56+a ≤ s ∧ (s=58 → ∀ r ∈ L, r.d ≤ 2) := by
  have c := chargeBound a L h
  rw [weight] at c
  constructor
  · apply Nat.le_of_mul_le_mul_right _ pos
    rw [show 56+a = a-2+58 by omega, Nat.add_mul]
    omega
  · intro hs
    rw [hs] at id
    exact rigid L (by omega)

theorem rowSum (n c : Nat) (L : List Nat) (size : L.length=n)
    (h : ∀ v ∈ L, c ≤ v) : n*c ≤ L.sum := by
  subst n
  induction L with
  | nil => simp
  | cons v L ih =>
    simp only [List.length_cons, Nat.succ_mul, List.sum_cons]
    have hv := h v (by simp)
    have hl := ih (fun w hw => h w (by simp [hw]))
    omega

theorem minimum (m a : Nat) (L : List Nat) (size : L.length=58)
    (h : ∀ v ∈ L, 56+a ≤ v) (total : L.sum=2*m+56*a) : 1624+a ≤ m := by
  have := rowSum _ _ _ size h
  omega

theorem smallSlack (L : List Nat)
    (total : L.sum ≤ 1627+56) (h : ∀ u ∈ L, 29 ≤ u)
    (x y : Nat) (rest : List Nat) (len : rest.length=56)
    (decomp : x+y+rest.sum=L.sum) (sub : ∀ u ∈ rest, u ∈ L) :
    ¬ (30 ≤ x ∧ 30 ≤ y) := by
  have := rowSum _ 29 rest len (fun u hu => h u (sub u hu))
  omega

-- R is closed adjacency. Every minimum vertex and every high vertex
-- have a common point. Two common points exhaust more than the slack.
theorem noHigh {V : Type} (R : V → V → Prop) (low high : V → Prop)
    (refl : ∀ x, R x x) (sym : ∀ {x y}, R x y → R y x)
    (triangle : ∀ {x y t}, R x y → R x t → R y t → x ≠ y → x=t ∨ y=t)
    (common : ∀ x y, ∃ t, R x t ∧ R y t)
    (disjoint : ∀ x, low x → ¬ high x)
    (tight : ∀ {x y z t u}, low x → high y → high z →
      R x t → R y t → R x u → R z u → t=u)
    (two : ∀ {y}, high y → ∃ p q, p ≠ q ∧ y ≠ p ∧ y ≠ q ∧
        R y p ∧ R y q ∧ (low p ∨ high p) ∧ (low q ∨ high q))
    (x : V) (hx : low x) : ∀ y, ¬ high y := by
  intro y hy
  have apart : ∀ z, R y z → y ≠ z → ¬ low z := by
    intro z yz ne lz
    exact ne (tight lz hy hy (sym yz) (refl y) (refl z) yz)
  obtain ⟨p,q,pq,yp,yq,rp,rq,cp,cq⟩ := two hy
  have hp := cp.resolve_left (apart p rp yp)
  have hq := cq.resolve_left (apart q rq yq)
  obtain ⟨t,xt,yt⟩ := common x y
  have eq : ∀ z, high z → y ≠ z → R y z → z=t := by
    intro z hz ne adj
    obtain ⟨u,xu,zu⟩ := common x z
    have ut := tight hx hz hy xu zu xt yt
    subst u
    have yne : y ≠ x := by intro e; subst y; exact disjoint x hx hy
    have yt' : y ≠ t := by
      intro e
      subst t
      exact apart x (sym xt) yne hx
    exact (triangle adj yt zu ne).resolve_left yt'
  exact pq ((eq p hp yp rp).trans (eq q hq yq rq).symm)

theorem impossibleCounts (m t h : Nat) (lo : 1626 ≤ m) (hi : m ≤ 1627)
    (first : 57*m=29*t+h)
    (double : 30*h ≤ m*(m-1626) ∧ m*(m-1626) ≤ 31*h) : False := by
  have cases' : m=1626 ∨ m=1627 := by omega
  rcases cases' with rfl|rfl <;> simp at double <;> omega

theorem globalCount (p : Nat) (inc : 3250*1628 ≤ 5*p) : 1058200 ≤ p := by omega
theorem complementary (p : Nat) (inc : 3250*1628 ≤ 5*(58094400-p)) :
    p ≤ 57036200 := by omega

-- Combine the neighborhood argument and the terminal counts.
-- The geometric interpretation of R, the moment data, and the double counts
-- are hypotheses here. "tight" below is obtained from 58 half-weights.
theorem normalizedLower {V : Type} (R : V → V → Prop) (low high : V → Prop)
    (m a : Nat) (apos : 2 ≤ a) (aeven : a%2 = 0)
    (refl : ∀ x, R x x) (sym : ∀ {x y}, R x y → R y x)
    (triangle : ∀ {x y t}, R x y → R x t → R y t → x ≠ y → x=t ∨ y=t)
    (common : ∀ x y, ∃ t, R x t ∧ R y t)
    (disjoint : ∀ x, low x → ¬ high x)
    (two : ∀ {y}, high y → ∃ p q, p ≠ q ∧ y ≠ p ∧ y ≠ q ∧
        R y p ∧ R y q ∧ (low p ∨ high p) ∧ (low q ∨ high q))
    (witness : a=2 → ∃ x, low x)
    (weights : List Nat) (size : weights.length=58)
    (loc : ∀ v ∈ weights, 56+a ≤ v) (total : weights.sum=2*m+56*a)
    (r : V → Nat)
    (tall : ∀ {y t}, high y → R y t → 30 ≤ r t)
    (stats : ∀ {x t u}, low x → R x t → R x u → t ≠ u →
       ∃ rest : List Nat, rest.length=56 ∧ (∀ v ∈ rest, 29 ≤ v) ∧
         r t + r u + rest.sum=m+56)
    (counts : a=2 → m ≤ 1627 → (∀ y, ¬ high y) →
       ∃ t h : Nat, 57*m=29*t+h ∧ 30*h ≤ m*(m-1626) ∧ m*(m-1626) ≤ 31*h) :
    1628 ≤ m := by
  have lower := minimum m a weights size loc total
  by_cases hi : 1628 ≤ m
  · exact hi
  have small : m ≤ 1627 := by omega
  have a2 : a=2 := by omega
  obtain ⟨x,hx⟩ := witness a2
  have tight : ∀ {z y k t u}, low z → high y → high k →
      R z t → R y t → R z u → R k u → t=u := by
    intro z y k t u hz hy hk zt yt zu ku
    by_cases eq : t=u
    · exact eq
    obtain ⟨rest, len, mins, eqsum⟩ := stats hz zt zu eq
    have := rowSum _ _ _ len mins
    have := tall hy yt
    have := tall hk ku
    omega
  have none := noHigh R low high refl sym triangle common disjoint tight two x hx
  obtain ⟨t,h,first,double⟩ := counts a2 small none
  exact False.elim (impossibleCounts m t h (by omega) small first double)

theorem rankCriterion (r k : Nat) (rankNull : r+k=89376) (allOdd : 1 ≤ k) :
    r ≤ 89375 ∧ (r = 89375 ↔ k=1) := by omega

#print axioms normalizedLower
#print axioms rankCriterion
#print axioms expansion
#print axioms flipCycle
#print axioms rowBit
#print axioms weightIdentity
#print axioms chargeBound
#print axioms rigid
#print axioms localBound
#print axioms rowSum
#print axioms minimum
#print axioms smallSlack
#print axioms noHigh
#print axioms impossibleCounts
#print axioms globalCount
#print axioms complementary
end Study353
