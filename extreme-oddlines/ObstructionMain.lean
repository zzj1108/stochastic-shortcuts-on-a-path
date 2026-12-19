import ProjectionMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
variable {L : Finset (Large G)} {i j k u v w : V}
variable (h : Moore G 57) (s : Family97 C x L) (t : L.card = 57)
variable (b : B ∈ L) (g : Arm107 C x B A)
variable {H J K M : Large G} {p q r a c : V}
def poly118 (m u v a : Q116) : Q116 :=
  let N := a - v + u*(1-a)
  N*((1-a-m)*N - (1-m)*a*(1-a))
theorem root118 {m u v a : Q116} (r : Slice117 m u v) (ao : a ≠ 0) (bo : 1-a ≠ 0) :
    poly118 m u v a = 0 := by
  have inv : ∀ z : Q116, z ≠ 0 → ∃ i : Q116, i*z = 1 := by decide
  obtain ⟨i,l⟩ := inv _ bo
  let k := (a-v)*i
  have eq : a = v+k*(1-a) := by
    unfold k
    rw [mul_assoc,l,mul_one]
    ring
  obtain ⟨f,p,q⟩ := r k
  have qa := q a ao bo eq
  have hN : a-v+u*(1-a) = (u+k)*(1-a) := by
    calc
      _ = (v+k*(1-a))-v+u*(1-a) := by rw [← eq]
      _ = _ := by ring
  unfold poly118
  dsimp only
  rw [hN]
  by_cases o : u+k = 0
  · rw [o,zero_mul,zero_mul]
  have h1 : 1-m = f*(u+k) := sub_eq_iff_eq_add'.mpr (p o)
  have h2 : 1-a-m = f*a := sub_eq_iff_eq_add'.mpr qa
  rw [h1,h2]
  ring

theorem impossible118 {m u v : Q116} (mo : m ≠ 1) (uv : u ≠ v) (r : Slice117 m u v) : False := by
  have eq : poly118 m u v 0 = 10*poly118 m u v 2 - 20*poly118 m u v 3 +
      15*poly118 m u v 4 - 4*poly118 m u v 5 := by
    unfold poly118
    ring
  rw [root118 r (by decide : (2:Q116) ≠ 0) (by decide),
    root118 r (by decide : (3:Q116) ≠ 0) (by decide),
    root118 r (by decide : (4:Q116) ≠ 0) (by decide),
    root118 r (by decide : (5:Q116) ≠ 0) (by decide)] at eq
  have clean : (u-v)*((1-m)*(u-v)) = 0 := by
    calc
      _ = poly118 m u v 0 := by unfold poly118; ring
      _ = 0 := by rw [eq]; ring
  have nz : ∀ a b : Q116, a ≠ 0 → b ≠ 0 → a*b ≠ 0 := by decide
  exact nz _ _ (sub_ne_zero.mpr uv) (nz _ _ (sub_ne_zero.mpr mo.symm) (sub_ne_zero.mpr uv)) clean
include h s t b in
theorem triangle118 (e : E ∈ L) (j : H ∈ L) (be : B ≠ E) (eh : E ≠ H) (bh : B ≠ H)
    (c' : Chart116 G x L B E H) (oq : c'.o ≠ c'.q)
    (fb : Full115 C x B) (fe : Full115 C x E) (fh : Full115 C x H) : False := by
  obtain ⟨_,_,_,mo,uv,r⟩ := slices117 h s t b e j be eh bh c' oq fb fe fh
  exact impossible118 mo uv r
#print axioms root118
#print axioms impossible118
#print axioms triangle118

end Shortcuts.Horizon.Trade
