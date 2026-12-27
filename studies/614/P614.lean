import Std
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace S614

def gap (n d c : Int) := 56*n-2*d-3*c
def tailOK (r : Int) := r=0 ∨ 4≤r
def region (n d c : Int) := 0≤d ∧ 0≤c ∧ c≤17*n+d ∧ tailOK (gap n d c)
def row (d c : Int) := 0≤d ∧ 0≤c ∧ tailOK (gap 1 d c)
theorem one (d c : Int) : region 1 d c ↔ row d c := by
  unfold region row tailOK gap
  omega
theorem tailAdd {x y : Int} (a : tailOK x) (b : tailOK y) : tailOK (x+y) := by
  unfold tailOK at *
  omega
theorem join {n d c t s : Int} (a : region n d c) (b : row t s) :
    region (n+1) (d+t) (c+s) := by
  have h := (one t s).mpr b
  unfold region tailOK gap at *
  omega
def strip (n d c t s : Int) := row t s ∧ region (n-1) (d-t) (c-s)
theorem top {n d c : Int} (hn : 2≤n) (r : region n d c) (hc : 18≤c) :
    strip n d c 1 18 ∨ strip n d c 0 17 := by
  unfold strip row region gap tailOK at *
  omega
theorem rightEdge {n d c : Int} (hn : 2≤n) (r : region n d c)
    (hc : c≤17) (hd : 28≤d) : strip n d c 28 0 := by
  unfold strip row region gap tailOK at *
  omega
theorem low {n d c : Int} (hn : 2≤n) (r : region n d c)
    (hc : c≤17) (hd : d≤27) :
    strip n d c 0 c ∨ strip n d c 1 c ∨ strip n d c 25 2 := by
  unfold strip row region gap tailOK at *
  omega
theorem peel {n d c : Int} (hn : 2≤n) (r : region n d c) :
    ∃ t s, strip n d c t s := by
  by_cases h : 18≤c
  · rcases top hn r h with h|h
    · exact ⟨1,18,h⟩
    · exact ⟨0,17,h⟩
  have u : c≤17 := by omega
  by_cases v : 28≤d
  · exact ⟨28,0,rightEdge hn r u v⟩
  rcases low hn r u (by omega) with h|h|h
  · exact ⟨0,c,h⟩
  · exact ⟨1,c,h⟩
  · exact ⟨25,2,h⟩

inductive Pack : Nat → Int → Int → Prop
| nil : Pack 0 0 0
| add {n : Nat} {d c t s : Int} : Pack n d c → row t s → Pack (n+1) (d+t) (c+s)
theorem necessary {n : Nat} {d c : Int} (h : Pack n d c) : region n d c := by
  induction h with
  | nil => unfold region gap tailOK; omega
  | add _ r ih => exact_mod_cast join ih r
theorem sufficient (n : Nat) (d c : Int) (h : region n d c) : Pack n d c := by
  induction n generalizing d c with
  | zero =>
    unfold region tailOK gap at h
    have e : d=0 := by omega
    have f : c=0 := by omega
    subst d c
    exact Pack.nil
  | succ n ih =>
    by_cases u : n=0
    · subst n
      have r : row d c := (one _ _).mp h
      simpa using Pack.add Pack.nil r
    obtain ⟨t,s,b,r⟩ := peel (by omega) h
    have q := Pack.add (ih (d-t) (c-s) (by simpa using r)) b
    simpa using q
theorem exactProjection (n : Nat) (d c : Int) : Pack n d c ↔ region n d c :=
  ⟨necessary,sufficient n d c⟩

def N : Int := 95095000
def T : Int := 266266000
def W (p : Int) := 60*(T-p)
def U (a : Int) := 9*(360*T-a)
structure Counts (p a c z j : Int) : Prop where
  cycles : Pack 95095000 (10*p) c
  marks : z ≤ 2*c
  empty : 0≤j
  budget : W p+2*j ≤ U a+2*z
variable {p a c z j : Int} (h : Counts p a c z j)
include h
theorem cap : c ≤ 17*N+10*p ∧ 3*c+20*p≤56*N := by
  have q := necessary h.cycles
  unfold region tailOK gap at q
  unfold N
  omega
theorem transfer : 10*p ≥ c-17*N ∧ 100*p ≥ 60*T-68*N-U a+2*j := by
  have := cap h; have := h.marks; have b := h.budget; unfold W at b
  omega
theorem zero (hp : p=0) : c ≤ 1616615000 ∧ a ≤ 94799148888 := by
  have b := transfer h; have := h.empty
  unfold T N U at * <;> simp only [T] at b
  omega
theorem excluded (ha : a ≥ 94869589629) : p ≥ 6339667 := by
  have b := transfer h; have := h.empty
  simp only [U,N,T] at b
  omega
theorem newEdge (hp : p=0) (ha : a=94799148888) :
    4*(17*N-c) + 2*(2*c-z) + 2*j ≤ 8 ∧ c≥17*N-2 ∧ j≤4 := by
  have b := cap h; have q := h.budget; have := h.empty; have := h.marks
  simp only [W,U,T,N] at *
  omega
omit h in
theorem endpoint : Pack 95095000 0 1616615000 := by
  apply sufficient
  unfold region gap tailOK
  omega
#print axioms one
#print axioms tailAdd
#print axioms join
#print axioms top
#print axioms rightEdge
#print axioms low
#print axioms peel
#print axioms necessary
#print axioms sufficient
#print axioms exactProjection
#print axioms cap
#print axioms transfer
#print axioms zero
#print axioms excluded
#print axioms newEdge
#print axioms endpoint
end S614
