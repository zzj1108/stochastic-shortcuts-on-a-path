import Detour22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

variable {e a b : Chord n} {p : ℝ} {w : ℕ}
def Site (e a b : Chord n) (x : Fin n) : Prop :=
  x=e.1 ∨ x=e.2 ∨ x=a.1 ∨ x=a.2 ∨ x=b.1 ∨ x=b.2

structure Bands (S : Fin n→Prop) (w : ℕ) (c : Fin n→ℕ) : Prop where
  bound : ∀ x, S x → c x≤2
  mono : ∀ x y, S x → S y → x.val≤y.val → c x≤c y
  narrow : ∀ x y, S x → S y → c x=c y → close w x y

def inside (S : Fin n→Prop) (e : Chord n) := S e.1 ∧ S e.2
def rank (c : Fin n→ℕ) (e : Chord n) := c e.1 + c e.2

variable {S : Fin n→Prop} {c : Fin n→ℕ}

theorem exclude_loop (opt : Optimal e a b p) (hp:0<p) (hu:p≤1) (hn:7≤n)
    (high : regime n w p) (cover : Bands S w c) (u : inside S e) :
    c e.1<c e.2 ∧ c e.2≤2 := by
  have h:=opt.1.1
  unfold admissible at h
  have l:=cover.mono _ _ u.1 u.2 (by omega)
  refine ⟨lt_of_le_of_ne l ?_,cover.bound _ u.2⟩
  intro eq
  have j:=cover.narrow _ _ u.1 u.2 eq
  have g:=long opt hp hu hn
  have z : n+89<98*w:=by unfold span at g;unfold close at j;omega
  have r : (n:ℝ)+89<98*(w:ℝ):=by exact_mod_cast z
  unfold regime at high
  linarith only [high,r,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) w]

theorem distinct (opt : Optimal e a b p) (hp:0<p) (hu:p≤1) (hn:7≤n)
    (high : regime n w p) (cover : Bands S w c) (u : inside S e) (v : inside S a) :
    rank c e≠rank c a := by
  have i:=exclude_loop opt hp hu hn high cover u
  have j:=exclude_loop opt.flip hp hu hn high cover v
  intro eq
  unfold rank at eq
  exact exclude_parallel opt hp hu hn high (cover.narrow _ _ u.1 v.1 (by omega))
    (cover.narrow _ _ u.2 v.2 (by omega))

theorem ordered_bands (opt : Optimal e a b p) (hp:0<p) (hu:p≤1) (hn:7≤n)
    (high : regime n w p) (cover : Bands S w c)
    (u : inside S e) (v : inside S a) (z : inside S b)
    (le : rank c e≤rank c a) (ab : rank c a≤rank c b) : False := by
  have i:=exclude_loop opt hp hu hn high cover u
  have j:=exclude_loop opt.flip hp hu hn high cover v
  have k:=exclude_loop opt.swap.flip hp hu hn high cover z
  have x:=distinct opt hp hu hn high cover u v
  have y:=distinct opt.flip.swap hp hu hn high cover v z
  unfold rank at le ab x y
  have l:=cover.narrow _ _ u.1 v.1 (by omega)
  have m:=cover.narrow _ _ u.2 z.1 (by omega)
  have r:=cover.narrow _ _ v.2 z.2 (by omega)
  have sum:span e+span b≤n+w := by
    have eu:=opt.1.1
    have bu:=opt.1.2.2.1
    unfold admissible at eu bu
    unfold close at m
    unfold span;omega
  by_cases h:2*span e≤n+w
  · exact exclude_triangle opt hp hu hn high h
      (route [a,b] l r (And.symm m) (member a _ (by simp)).1 (member b _ (by simp)).2)
  · exact exclude_triangle opt.swap.flip hp hu hn high (by omega)
      (route [e,a] (And.symm m) l r (member e _ (by simp)).2 (member a _ (by simp)).1)

theorem no_bands (opt : Optimal e a b p) (hp:0<p) (hu:p≤1) (hn:7≤n)
    (high : regime n w p) (cover : Bands (Site e a b) w c) : False := by
  have u : inside (Site e a b) e:=by simp [inside,Site]
  have v : inside (Site e a b) a:=by simp [inside,Site]
  have z : inside (Site e a b) b:=by simp [inside,Site]
  have q (d f g : Chord n) (o : Optimal d f g p)
      (i : inside (Site e a b) d) (j : inside (Site e a b) f) (k : inside (Site e a b) g)
      (s : rank c d≤rank c f) (t : rank c d≤rank c g) : False := by
    rcases le_total (rank c f) (rank c g) with h|h
    · exact ordered_bands o hp hu hn high cover i j k s h
    · exact ordered_bands o.swap hp hu hn high cover i k j t h
  by_cases h : rank c e≤rank c a ∧ rank c e≤rank c b
  · exact q _ _ _ opt u v z h.1 h.2
  by_cases l : rank c a≤rank c b
  · exact q _ _ _ opt.flip v u z (by omega) l
  exact q _ _ _ opt.swap.flip z u v (by omega) (by omega)

#print axioms no_bands
end Reentry.Exchange
