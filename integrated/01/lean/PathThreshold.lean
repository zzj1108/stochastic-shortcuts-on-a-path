import MainExamples
set_option autoImplicit false
namespace Shortcuts.Audit

-- Numerator of the expected saving, with denominator (on + off)^2.
def gain {n : Nat} (e f : Chord n) (on off : Nat) : Nat :=
  let base := total (@pathDist n)
  let de := relax pathDist e.1 e.2
  let df := relax pathDist f.1 f.2
  on*off*(base-total de) + on*off*(base-total df) +
  on*on*(base-total (relax de f.1 f.2))

theorem gain_formula {n : Nat} (e f : Chord n) (u v : Nat) :
    gain e f u v = u * score (profile e f) u v :=
  states (profile e f) (total (@pathDist n)-total (relax pathDist e.1 e.2))
    (total (@pathDist n)-total (relax pathDist f.1 f.2)) u v rfl

def Optimal {n : Nat} (e f : Chord n) (u v : Nat) : Prop :=
  valid e f = true ∧ ∀ x y : Chord n, valid x y = true → gain x y u v ≤ gain e f u v

theorem switch_iff {n L H : Nat} {a b : Profile} (c : FirstCertificate n a b L H)
    (e f : Chord n) (hv : valid e f = true) (hp : profile e f = a)
    (u v : Nat) :
    Optimal e f u v ↔ u*(L+H) ≤ (u+v)*L := by
  rw [Nat.mul_add,Nat.add_mul,Nat.add_le_add_iff_left]
  constructor
  · intro h
    apply Classical.byContradiction
    intro late
    have lt := Nat.lt_of_not_ge late
    have u0 : 0 < u := by
      cases u with
      | zero => simp at lt
      | succ _ => omega
    obtain ⟨x,y,hxy,p⟩ := c.attainB
    have bound := h.2 x y hxy
    rw [gain_formula,gain_formula,hp,p] at bound
    exact (Nat.not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_left (c.after u v lt) u0)
  · intro early
    refine ⟨hv,fun x y hxy => ?_⟩
    rw [gain_formula,gain_formula,hp]
    exact Nat.mul_le_mul_left u (c.before x y hxy u v early)

theorem path_threshold (n : Nat) (hn : sizeCut ≤ n) :
    ∃ (e f x y : Chord n) (L H : Nat),
      valid e f = true ∧ valid x y = true ∧ Initial n (profile e f) ∧
      0 < L ∧ 0 < H ∧
      (L+H) ≤ (1+36000*(n*n))*L ∧ n*L ≤ upperConstant*(L+H) ∧
      (∀ u v, Optimal e f u v ↔ u*(L+H) ≤ (u+v)*L) ∧
      Optimal x y L H ∧ gain e f L H = gain x y L H ∧
      (∀ u v, (u+v)*L < u*(L+H) → gain e f u v < gain x y u v) := by
  obtain ⟨a,b,L,H,ini,c,low,high⟩ := uniform_first n hn
  obtain ⟨e,f,hv,hp⟩ := c.attainA
  obtain ⟨x,y,hxy,p⟩ := c.attainB
  have tie : gain e f L H = gain x y L H := by
    rw [gain_formula,gain_formula,hp,p,c.tie]
  have opt := switch_iff c e f hv hp
  refine ⟨e,f,x,y,L,H,hv,hxy,hp.symm ▸ ini,c.positive.1,c.positive.2,?_,?_,opt,?_,tie,?_⟩
  · rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_left low L
  · exact Nat.le_trans high (Nat.mul_le_mul_left _ (Nat.le_add_left H L))
  · refine ⟨hxy, fun i j hij => ?_⟩
    rw [←tie]
    exact ((opt L H).2 (Nat.le_of_eq (Nat.mul_comm _ _))).2 i j hij
  · intro u v late
    rw [Nat.add_mul,Nat.mul_add,Nat.add_lt_add_iff_left] at late
    have pos : 0 < u := by
      cases u with
      | zero => simp at late
      | succ _ => omega
    rw [gain_formula,gain_formula,hp,p]
    exact Nat.mul_lt_mul_of_pos_left (c.after u v late) pos

#print axioms gain_formula
#print axioms switch_iff
#print axioms path_threshold
end Shortcuts.Audit
