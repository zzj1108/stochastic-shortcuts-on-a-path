import ChartMain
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
def Slice117 (m u v : Q116) : Prop :=
  ∀ k : Q116, ∃ f : Q116, (u+k ≠ 0 → 1 = m+f*(u+k)) ∧
    ∀ a : Q116, a ≠ 0 → 1-a ≠ 0 → a = v+k*(1-a) → 1-a = m+f*a

include h s t in
theorem coord117 (d : Dir111 C x L B A p y) (q' : q ∈ block97 x B)
    (f : Q116 → V) (all' : ∀ v ∈ block97 x B, v ≠ q → ∃ i, f i = v) :
    ∃ i, Dir111 C x L B A q (f i) := by
  obtain ⟨j,e⟩ := inverse115 h s t d q'
  obtain ⟨i,rfl⟩ := all' j e.atY (e.diff h s)
  exact ⟨i,e⟩

include h s t b in
theorem slices117 (e : E ∈ L) (j : H ∈ L) (be : B ≠ E) (eh : E ≠ H) (bh : B ≠ H)
    (c' : Chart116 G x L B E H) (oq' : c'.o ≠ c'.q) (fb : Full115 C x B) (fe : Full115 C x E) (fh : Full115 C x H) :
    ∃ m u v : Q116, m ≠ 1 ∧ u ≠ v ∧ Slice117 m u v := by
  obtain ⟨A,d⟩ := realize115 h s t b fb c'.by' c'.bo c'.yo
  obtain ⟨m,d'⟩ := coord117 h s t d c'.bq c'.μ c'.bm
  have mo : m ≠ 1 := by
    intro eq
    subst m
    rw [c'.y1] at d'
    have oq := (law110 h s t b d.arm d.atY d'.atY d.code d'.code).mp rfl
    exact oq' oq
  obtain ⟨F,r⟩ := realize115 h s t e fe (c'.eb 0).1 c'.eo (c'.eb 0).2
  obtain ⟨J,l⟩ := realize115 h s t e fe (c'.eb 1).1 c'.eo (c'.eb 1).2
  obtain ⟨u,r'⟩ := coord117 h s t r c'.ep c'.ν c'.en
  obtain ⟨v,l'⟩ := coord117 h s t l c'.ep c'.ν c'.en
  have uv : u ≠ v := by
    intro eq
    subst v
    have fj := swap115 h s t r l r' l'
    subst J
    exact c'.distinct ((law110 h s t e r.arm r.atY l.atY r.code l.code).mpr rfl)
  refine ⟨m,u,v,mo,uv,?_⟩
  intro k
  obtain ⟨K,w⟩ := realize115 h s t j fh (c'.hk k).1 c'.hp (c'.hk k).2
  obtain ⟨f,w'⟩ := coord117 h s t w c'.hq c'.φ c'.hf
  refine ⟨f,fun o => test116 h s t c' be eh bh d d' r r' w w' o (by decide : (1:Q116) ≠ 0)
    (by ring) (by ring),?_⟩
  intro a ao bo eq
  exact test116 h s t c' be eh bh d d' l l' w w' ao bo (by ring) eq
#print axioms coord117
#print axioms slices117

end Shortcuts.Horizon.Trade
