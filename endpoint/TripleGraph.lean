import FiniteChecks
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Triple
open Shortcuts
variable {n : Nat}

theorem tripleShortest (e f g : Chord n) (x y : Fin n) :
    let A := addEdge (addEdge (addEdge PathAdj e.1 e.2) f.1 f.2) g.1 g.2
    let k := relax (relax (relax pathDist e.1 e.2) f.1 f.2) g.1 g.2 x y
    Walk A x y k ∧ ∀ j, Walk A x y j → k ≤ j :=
  (insertExact (insertExact (insertExact (pathExact n) e.1 e.2) f.1 f.2) g.1 g.2).shortest x y

structure Data where
  S : Nat
  T : Nat
  U : Nat
  deriving DecidableEq, Repr

def data (e f g : Chord n) : Data :=
  let base := total (@pathDist n)
  let de := relax pathDist e.1 e.2
  let df := relax pathDist f.1 f.2
  let dg := relax pathDist g.1 g.2
  let ef := relax de f.1 f.2
  let eg := relax de g.1 g.2
  let fg := relax df g.1 g.2
  ⟨(base-total de)+(base-total df)+(base-total dg),
    (base-total ef)+(base-total eg)+(base-total fg),
    base-total (relax ef g.1 g.2)⟩

def chords : List (Chord 7) := [(0,2),(0,3),(0,4),(0,5),(0,6),
  (1,3),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(3,5),(3,6),(4,6)]
def idx (e : Chord 7) := 7*e.1.val+e.2.val
def legal (e : Chord n) := e.1.val+1<e.2.val

def A : Data := ⟨44,56,21⟩
def B : Data := ⟨43,58,22⟩
def C : Data := ⟨40,57,23⟩
def dominates (x y : Data) : Bool := x.S≥y.S && x.T≥y.T && x.U≥y.U

theorem exhaustive : ∀ a b : Fin 7, a.val+1<b.val ↔ (a,b)∈chords := by decide

theorem witnesses :
    data (n:=7) (0,5) (1,5) (1,6)=A ∧
    data (n:=7) (0,4) (1,5) (1,6)=B ∧
    data (n:=7) (0,4) (0,5) (2,6)=C ∧
    data (n:=7) (0,3) (0,6) (1,4)=⟨34,50,21⟩ ∧
    data (n:=7) (0,2) (1,5) (2,5)=⟨33,53,20⟩ := by decide

private theorem enum : ∀ e∈chords, ∀ f∈chords, idx e<idx f →
    ∀ g∈chords, idx f<idx g →
    let v := data e f g
    (dominates A v || dominates B v || dominates C v)=true := by decide

theorem frontier (e f g : Chord 7) (i : legal e) (j : legal f) (k : legal g)
    (a : idx e<idx f) (b : idx f<idx g) :
    dominates A (data e f g)=true ∨ dominates B (data e f g)=true ∨
    dominates C (data e f g)=true := by
  have h := enum e ((exhaustive _ _).mp i) f ((exhaustive _ _).mp j) a g ((exhaustive _ _).mp k) b
  simpa only [Bool.or_eq_true,or_assoc] using h

#print axioms tripleShortest
#print axioms exhaustive
#print axioms witnesses
#print axioms frontier
end Triple
