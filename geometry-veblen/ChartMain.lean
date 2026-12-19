import InverseMain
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
abbrev Q116 := ZMod 7

structure Chart116 (G : Net V) (x : V) (L : Finset (Large G)) (B E H : Large G) where
  o : V
  p : V
  q : V
  y : V
  β : Q116 → V
  μ : Q116 → V
  ν : Q116 → V
  κ : Q116 → V
  φ : Q116 → V
  pt : Q116 → Q116 → V
  bo : o ∈ block97 x B
  eo : o ∈ block97 x E
  ep : p ∈ block97 x E
  hp : p ∈ block97 x H
  bq : q ∈ block97 x B
  hq : q ∈ block97 x H
  by' : y ∈ block97 x B
  yo : y ≠ o
  y1 : μ 1 = y
  eb : ∀ i, β i ∈ block97 x E ∧ β i ≠ o
  distinct : β 0 ≠ β 1
  hk : ∀ i, κ i ∈ block97 x H ∧ κ i ≠ p
  bm : ∀ v ∈ block97 x B, v ≠ q → ∃ i, μ i = v
  en : ∀ v ∈ block97 x E, v ≠ p → ∃ i, ν i = v
  hf : ∀ v ∈ block97 x H, v ≠ q → ∃ i, φ i = v
  away : ∀ a b : Q116, a ≠ 0 → b ≠ 0 →
    pt a b ∈ G.N x ∧ pt a b ∉ B.pts ∧ pt a b ∉ E.pts ∧ pt a b ∉ H.pts
  be : ∀ a b i, a ≠ 0 → b ≠ 0 → b + i*a = 1 → on114 x y (β i) (pt a b) L
  eh : ∀ a b n k, a ≠ 0 → b ≠ 0 → a = n + k*b → on114 x (ν n) (κ k) (pt a b) L
  bh : ∀ a b m f, a ≠ 0 → b ≠ 0 → on114 x (μ m) (φ f) (pt a b) L → b = m + f*a

variable (c' : Chart116 G x L B E H)
include h s t in
theorem test116 (be : B ≠ E) (eh : E ≠ H) (bh : B ≠ H)
    {a b i m n k f : Q116}
    (d : Dir111 C x L B A c'.o c'.y) (d' : Dir111 C x L B A c'.q (c'.μ m))
    (e : Dir111 C x L E F c'.o (c'.β i)) (e' : Dir111 C x L E F c'.p (c'.ν n))
    (j : Dir111 C x L H K c'.p (c'.κ k)) (j' : Dir111 C x L H K c'.q (c'.φ f))
    (a0 : a ≠ 0) (b0 : b ≠ 0) (l : b + i*a = 1) (r : a = n + k*b) :
    b = m + f*a := by
  obtain ⟨v,w,u,z⟩ := c'.away a b a0 b0
  exact c'.bh a b m f a0 b0 (concur114 h s t d e be eh bh e' j d' j' v w u z
    (c'.be a b i a0 b0 l) (c'.eh a b n k a0 b0 r))
#print axioms test116

end Shortcuts.Horizon.Trade
