import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
namespace Switch

-- Displacement action on a seven-point invariant line through a fixed point.
theorem twoFixed (count : Nat) (grid : 2+5*4 ≤ count) (missing : count+1+5*6 ≤ 49) :
    False := by omega

theorem evenOrder (n fixed : Nat) (a : 0<n) (b : 2 ∣ n) (c : fixed≤1)
    (d : n ∣ 49-fixed) (r : fixed=1 → n ∣ 6) : fixed=1 ∧ (n=2 ∨ n=6) := by
  have z := Nat.dvd_trans b d
  have e : fixed=1 := by omega
  have h := r e
  have l := Nat.le_of_dvd (by decide : 0<6) h
  have n4 : n≠4 := by intro q;rw [q] at h;contradiction
  omega

theorem swappedInvolution {X : Type} (f : X → X) (inv : ∀ x, f (f x)=x)
    (L : X → Prop) (x : X) (a : L x) (b : L (f x))
    (unique : ∀ y, L y → L (f y) → y=x) : f x=x :=
  unique _ b (by rw [inv];exact a)

-- A projection and its inverse match both exceptional directions up to transposition.
theorem transport (ij jk ik : Bool) (comp : (ij ^^ jk) = ik) :
    (ij ^^ ik) = jk := by revert comp; cases ij <;> cases jk <;> cases ik <;> decide

theorem consistent {I : Type} (s t : I → Bool) (r : I)
    (h : ∀ i, (s r ^^ s i) = (t r ^^ t i)) :
    ∃ u : Bool, ∀ i, t i = (s i ^^ u) := by
  refine ⟨s r ^^ t r,fun i => ?_⟩
  have v := h i
  revert v
  cases s r <;> cases t r <;> cases s i <;> cases t i <;> decide

theorem twoMoves {X Y Z : Type} (join : X → Y → Z)
    (A : X → Prop) (B : Y → Prop) (C : Z → Prop) (x : X) (y : Y)
    (hx : A x) (hy : B y) (hz : C (join x y))
    (left : ∀ u, A u → C (join x y) → C (join u y))
    (right : ∀ u v, A u → B v → C (join u y) → C (join u v)) :
    ∀ u v, A u → B v → C (join u v) := by
  have base := right x y hx hy hz
  exact fun u v hu hv => right u v hu hv (left u hu base)
def labels : List Nat := [0, 1, 1, 3, 1, 3, 3, 7, 1, 3, 3, 7, 3, 7, 7, 15, 1, 3, 3, 7, 3, 7, 7, 23, 3, 7, 7, 15, 7, 23, 15, 7, 1, 3, 3, 7, 3, 7, 7, 23, 3, 7, 7, 15, 7, 15, 23, 7, 3, 7, 7, 15, 7, 15, 15, 7, 7, 23, 23, 7, 15, 7, 7, 3, 1, 3, 3, 7, 3, 7, 7, 15, 3, 7, 7, 23, 7, 15, 23, 7, 3, 7, 7, 23, 7, 15, 15, 7, 7, 15, 15, 7, 23, 7, 7, 3, 3, 7, 7, 15, 7, 23, 15, 7, 7, 23, 15, 7, 15, 7, 7, 3, 7, 15, 23, 7, 23, 7, 7, 3, 15, 7, 7, 3, 7, 3, 3, 1, 1, 3, 3, 7, 3, 7, 7, 15, 3, 7, 7, 23, 7, 23, 15, 7, 3, 7, 7, 15, 7, 15, 23, 7, 7, 15, 23, 7, 15, 7, 7, 3, 3, 7, 7, 23, 7, 15, 15, 7, 7, 15, 15, 7, 23, 7, 7, 3, 7, 23, 15, 7, 23, 7, 7, 3, 15, 7, 7, 3, 7, 3, 3, 1, 3, 7, 7, 15, 7, 23, 23, 7, 7, 15, 15, 7, 15, 7, 7, 3, 7, 23, 15, 7, 15, 7, 7, 3, 23, 7, 7, 3, 7, 3, 3, 1, 7, 15, 23, 7, 15, 7, 7, 3, 23, 7, 7, 3, 7, 3, 3, 1, 15, 7, 7, 3, 7, 3, 3, 1, 7, 3, 3, 1, 3, 1, 1, 0]
def ranks : List Nat := [0, 0, 1, 0, 2, 2, 1, 0, 2, 1, 3, 5, 2, 5, 1, 0, 3, 3, 2, 2, 3, 2, 5, 0, 3, 3, 4, 2, 2, 3, 1, 3, 3, 3, 4, 6, 3, 4, 3, 3, 3, 3, 3, 3, 4, 3, 1, 4, 3, 5, 2, 4, 3, 4, 2, 4, 3, 3, 2, 6, 2, 4, 4, 4, 3, 3, 4, 4, 3, 4, 5, 4, 2, 1, 4, 4, 2, 1, 2, 5, 4, 5, 4, 2, 3, 2, 3, 3, 4, 3, 4, 3, 2, 6, 5, 3, 3, 3, 4, 4, 3, 4, 3, 5, 4, 1, 3, 4, 2, 2, 5, 4, 3, 3, 3, 5, 3, 6, 6, 3, 3, 4, 5, 3, 5, 2, 5, 2, 1, 4, 1, 4, 2, 4, 3, 4, 2, 5, 5, 4, 4, 4, 3, 4, 3, 4, 1, 3, 3, 4, 1, 5, 4, 4, 4, 4, 4, 5, 4, 4, 2, 4, 5, 3, 2, 4, 3, 5, 2, 4, 2, 4, 2, 5, 6, 5, 4, 3, 1, 3, 4, 5, 2, 3, 4, 6, 5, 4, 5, 5, 4, 4, 3, 3, 3, 3, 5, 3, 3, 4, 3, 3, 4, 4, 4, 3, 6, 4, 3, 2, 3, 5, 3, 4, 4, 4, 3, 4, 5, 4, 7, 5, 4, 4, 2, 2, 4, 3, 2, 5, 4, 4, 1, 6, 3, 4, 3, 3, 4, 4, 1, 2, 6, 3, 6, 4, 2, 3, 1, 2, 3, 3, 1, 2, 1, 0]
def parents : List (Nat × Nat) := [(0, 0), (0, 0), (1, 0), (0, 0), (2, 0), (9, 1), (3, 0), (0, 0), (2, 1), (3, 1), (5, 0), (69, 0), (6, 0), (176, 2), (7, 0), (0, 0), (4, 2), (72, 0), (6, 2), (73, 0), (72, 1), (73, 1), (104, 1), (0, 0), (12, 0), (76, 0), (38, 2), (77, 0), (14, 0), (78, 0), (15, 0), (224, 3), (8, 2), (136, 2), (48, 1), (49, 1), (18, 0), (25, 1), (19, 0), (83, 0), (18, 1), (19, 1), (50, 1), (85, 0), (56, 2), (27, 1), (23, 0), (208, 3), (12, 2), (88, 0), (14, 2), (89, 0), (28, 2), (89, 1), (30, 2), (200, 3), (28, 0), (92, 0), (46, 2), (196, 3), (30, 0), (194, 3), (193, 3), (192, 3), (4, 1), (5, 1), (36, 1), (97, 0), (12, 1), (208, 2), (44, 1), (45, 1), (6, 1), (7, 1), (38, 1), (39, 1), (14, 1), (15, 1), (46, 1), (176, 3), (68, 1), (104, 0), (100, 1), (105, 0), (76, 1), (77, 1), (108, 1), (168, 3), (100, 2), (108, 0), (102, 1), (164, 3), (46, 0), (162, 3), (161, 3), (160, 3), (72, 2), (21, 1), (52, 1), (113, 0), (28, 1), (29, 1), (60, 1), (152, 3), (52, 0), (23, 1), (54, 1), (148, 3), (30, 1), (146, 3), (145, 3), (144, 3), (76, 2), (85, 1), (78, 2), (140, 3), (92, 1), (138, 3), (137, 3), (136, 3), (60, 0), (134, 3), (133, 3), (132, 3), (131, 3), (130, 3), (129, 3), (128, 3), (1, 2), (192, 0), (3, 2), (193, 0), (130, 0), (194, 0), (19, 2), (120, 3), (130, 1), (131, 1), (133, 0), (116, 3), (134, 0), (114, 3), (170, 1), (112, 3), (5, 2), (193, 1), (7, 2), (108, 3), (21, 2), (106, 3), (23, 2), (104, 3), (194, 1), (102, 3), (39, 2), (100, 3), (142, 0), (98, 3), (97, 3), (96, 3), (9, 2), (208, 0), (145, 0), (92, 3), (146, 0), (210, 0), (27, 2), (88, 3), (146, 1), (86, 3), (178, 1), (84, 3), (150, 0), (82, 3), (81, 3), (80, 3), (208, 1), (78, 3), (15, 2), (76, 3), (29, 2), (74, 3), (73, 3), (72, 3), (45, 2), (70, 3), (69, 3), (68, 3), (67, 3), (66, 3), (65, 3), (64, 3), (160, 0), (224, 0), (164, 1), (60, 3), (140, 1), (58, 3), (83, 2), (56, 3), (164, 0), (54, 3), (166, 1), (52, 3), (166, 0), (50, 3), (49, 3), (48, 3), (168, 0), (46, 3), (228, 1), (44, 3), (85, 2), (42, 3), (41, 3), (40, 3), (172, 0), (38, 3), (37, 3), (36, 3), (35, 3), (34, 3), (33, 3), (32, 3), (73, 2), (30, 3), (29, 3), (28, 3), (178, 0), (26, 3), (25, 3), (24, 3), (23, 3), (22, 3), (21, 3), (20, 3), (19, 3), (18, 3), (17, 3), (16, 3), (15, 3), (14, 3), (13, 3), (12, 3), (11, 3), (10, 3), (9, 3), (8, 3), (7, 3), (6, 3), (5, 3), (4, 3), (3, 3), (2, 3), (1, 3), (0, 0)]
def roots : List Nat := [1, 3, 7, 15, 23]
def image (g i : Nat) :=
  if g=0 then (if i=7 then 7 else (i+1)%7)
  else if g=1 then (if i=7 then 7 else (i*3)%7)
  else [7,1,4,5,2,3,6,0].getD i 0

def step (g x : Nat) : Nat :=
  if g=3 then 255-x else
  ((List.range 8).map fun i => if x.testBit i then 2^(image g i) else 0).sum
def lab (x : Nat) := labels.getD x 0
def height (x : Nat) := ranks.getD x 0
def valid (x : Nat) := 0<x ∧ x<255
def ok (x : Nat) : Bool :=
  let p := parents.getD x (0,0)
  (roots.contains (lab x)) &&
  ((List.range 4).all fun g =>
    let y := step g x
    0 < y && y < 255 && lab y == lab x) &&
  (if x==lab x then true else
    0 < p.1 && p.1 < 255 && p.2 < 4 && step p.2 p.1 == x &&
    height p.1 < height x)

theorem table : ((List.range 254).all (fun i => ok (i+1))) = true := by decide +kernel

theorem good {x : Nat} (h : valid x) : ok x = true := by
  unfold valid at h
  have a := List.all_eq_true.mp table (x-1) (List.mem_range.mpr (by omega))
  simpa [Nat.sub_add_cancel h.1] using a

theorem stable {x g : Nat} (h : valid x) (a : g<4) :
    valid (step g x) ∧ lab (step g x) = lab x := by
  have u := good h
  simp only [ok,Bool.and_eq_true,List.all_eq_true] at u
  have z := u.1.2 g (List.mem_range.mpr a)
  simpa [valid,and_assoc] using z

inductive Related : Nat → Nat → Prop where
  | refl (a) : Related a a
  | edge {a g} : valid a → g<4 → Related a (step g a)
  | symm {a b} : Related a b → Related b a
  | trans {a b c} : Related a b → Related b c → Related a c

theorem invariant {a b : Nat} (h : Related a b) : lab a=lab b := by
  induction h with
  | refl => rfl
  | edge h k => exact (stable h k).2.symm
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

theorem normalize (n x : Nat) (v : valid x) (l : height x < n) : Related x (lab x) := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases fix : x=lab x
    · exact fix ▸ (show Related x x from .refl _)
    let p := parents.getD x (0,0)
    have m : ((0 < p.1 ∧ p.1 < 255) ∧ p.2 < 4) ∧ step p.2 p.1 = x ∧ height p.1 < height x := by
      have z := good v
      simp [ok,fix,and_assoc] at z
      simpa [p,and_assoc] using z.2.2
    have e := Related.edge m.1.1 m.1.2
    rw [m.2.1] at e
    rw [← invariant e]
    exact e.symm.trans (ih p.1 m.1.1 (by omega))

theorem classification (x y : Nat) (a : valid x) (b : valid y) :
    Related x y ↔ lab x=lab y := by
  refine ⟨invariant,fun h => ?_⟩
  have i := normalize _ x a (Nat.lt_succ_self _)
  have j := normalize _ y b (Nat.lt_succ_self _)
  rw [h] at i
  exact i.trans j.symm

theorem representatives : (roots.map lab) = [1,3,7,15,23] := by decide
theorem complete (x : Nat) (a : valid x) : lab x ∈ roots := by
  have z := good a
  simp only [ok,Bool.and_eq_true] at z
  simpa using z.1.1
#print axioms evenOrder
#print axioms swappedInvolution
#print axioms consistent
#print axioms twoMoves
#print axioms classification
#print axioms representatives
#print axioms complete
end Switch
