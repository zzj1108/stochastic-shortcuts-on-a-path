import Std
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
namespace S613
def T : Int := 266266000
def W (p : Int) := 60*(T-p)
def U (a : Int) := 9*(360*T-a)
def bit (m j : Nat) : Int := ((m / (2^j)) % 2 : Nat)
def sum (n : Nat) (f : Nat → Int) := ((List.range n).map f).sum
def k (m : Nat) := sum 9 (bit m)
def conflict (m : Nat) := sum 9 (fun j => bit m j * bit m ((j+1)%9))
def adj (m : Nat) := sum 9 (fun j => bit m j * bit m ((j+2)%9))
def word (m : Nat) := conflict m=0 → 0 ≤ k m ∧ k m ≤ 4 ∧ 0 ≤ adj m ∧
    3*k m-9 ≤ adj m ∧ 4*adj m ≤ 3*k m
instance (m : Nat) : Decidable (word m) := by unfold word; infer_instance
theorem checkA : (List.range 512).all (fun m => decide (word m)) = true := by decide +kernel
theorem localA (m : Nat) (h : m < 512) : word m :=
  of_decide_eq_true (List.all_eq_true.mp checkA m (List.mem_range.mpr h))
def load (m i : Nat) := bit m (i%4)+bit m (i%4+4)
def hit (a b : Int) : Int := if a=b then 1 else 0
def d (m : Nat) := sum 4 (fun i => hit (load m i) 2)
def j (m : Nat) := sum 4 (fun i => hit (load m i) 0)
def dd (m : Nat) := sum 4 (fun i => hit (load m i) 2 * hit (load m (i+1)) 2)
def de (m : Nat) := sum 4 (fun i =>
  hit (load m i) 2 * hit (load m (i+1)) 0 + hit (load m i) 0 * hit (load m (i+1)) 2)
def triples (m : Nat) := sum 4 (fun i =>
  hit (load m i) 2 * load m (i+1) + load m i * hit (load m (i+1)) 2)
def neighbors (m : Nat) := sum 8 (fun i => bit m i * bit m ((i+1)%8))
def law (m : Nat) := 0 ≤ de m ∧ de m ≤ 2*j m ∧ 0 ≤ dd m ∧
    triples m + de m = 2*d m + 2*dd m ∧
    4*dd m ≤ triples m ∧ triples m ≤ neighbors m + 2*dd m
instance (m : Nat) : Decidable (law m) := by unfold law; infer_instance
theorem checkB : (List.range 256).all (fun m => decide (law m)) = true := by decide +kernel
theorem localB (m : Nat) (h : m < 256) : law m :=
  of_decide_eq_true (List.all_eq_true.mp checkB m (List.mem_range.mpr h))
def tot (xs : List Nat) (f : Nat → Int) := (xs.map f).sum
def validA (xs : List Nat) := ∀ m ∈ xs, m < 512 ∧ conflict m=0
def validB (ys : List Nat) := ∀ m ∈ ys, m < 256
theorem closedList (xs : List Nat) (h : validA xs) :
    0 ≤ tot xs k ∧ tot xs k ≤ 4*(xs.length : Int) ∧ 0 ≤ tot xs adj ∧
    3*tot xs k-9*xs.length ≤ tot xs adj ∧ 4*tot xs adj ≤ 3*tot xs k := by
  induction xs with
  | nil => simp [tot]
  | cons m xs ih =>
    have e := h m (by simp)
    have x := localA m e.1 e.2
    have y := ih (fun a b => h a (by simp [b]))
    simp only [tot,List.length_cons,Int.natCast_succ,List.map_cons,List.sum_cons] at y ⊢
    omega
theorem cycleList (ys : List Nat) (h : validB ys) :
    0 ≤ tot ys de ∧ tot ys de ≤ 2*tot ys j ∧ 0 ≤ tot ys dd ∧
    tot ys triples+tot ys de=2*tot ys d+2*tot ys dd ∧
    4*tot ys dd ≤ tot ys triples ∧ tot ys triples ≤ tot ys neighbors+2*tot ys dd := by
  induction ys with
  | nil => simp [tot]
  | cons m ys ih =>
    have x := localB m (h m (by simp))
    unfold law at x
    have y := ih (fun a b => h a (by simp [b]))
    simp only [tot,List.map_cons,List.sum_cons] at y ⊢
    omega
structure Census (p a c z r s y : Int) where
  xs : List Nat
  ys : List Nat
  va : validA xs
  vb : validB ys
  copies : c = xs.length
  paired : 2*z = tot xs k
  arcs : s = tot xs adj
  pairsB : z = tot ys d
  edges : 2*r = tot ys neighbors
  triplesB : 2*s = tot ys triples
  triangles : 3*y = tot ys dd
  first : 9*c ≤ W p
  second : W p + 2*tot ys j ≤ U a+2*z
  pos : 0 ≤ p
variable {p a c z r s y : Int} (h : Census p a c z r s y)
include h
theorem accounting : 0 ≤ z ∧ z ≤ 2*c ∧ 6*z-9*c ≤ s ∧ 2*s ≤ 3*z ∧
    6*y ≤ s ∧ s ≤ r+3*y ∧ 0 ≤ y ∧
    2*(z+3*y-s) = tot h.ys de ∧ 0 ≤ z+3*y-s ∧ z+3*y-s ≤ tot h.ys j := by
  have := cycleList _ h.vb; have := closedList _ h.va
  have := h.copies; have := h.paired; have := h.arcs
  have := h.pairsB; have := h.edges; have := h.triplesB; have := h.triangles
  omega
theorem balance : 2*tot h.ys j ≤ U a+2*z-W p ∧ 2*(z+3*y-s) ≤ U a+2*z-W p := by
  have := h.second; have := accounting h; omega
theorem extra : W p + 6*y ≤ U a+2*s ∧ W p ≤ U a+2*r ∧
    W p + 6*y ≤ U a+6*c ∧ 3*W p ≤ 5*U a+6*y := by
  have := h.first; have := balance h; have := accounting h; omega
theorem global : W p ≤ 3*U a-18*y ∧ 3*W p ≤ 5*U a+6*y := by
  have := extra h; have := h.first; omega
theorem pBounds : 60*p ≥ 60*T+18*y-3*U a ∧ 180*p ≥ 180*T-5*U a-6*y ∧
    60*p ≥ 60*T-U a-2*r ∧ 60*p ≥ 60*T-U a-2*s+6*y := by
  have := global h; have := extra h; unfold W at *; omega
theorem recover : 5*W p ≤ 9*U a := by have := global h; omega
theorem interval : 3*W p-5*U a ≤ 6*y ∧ 18*y ≤ 3*U a-W p := by
  have := global h; omega
theorem zeroTriangle (k0 : y=0) : 20*(T-p) ≤ 5*(360*T-a) := by
  have := global h; unfold W U at *; omega
theorem near (n : Int) (l : 9*U a -5*W p ≤ n) :
    0 ≤ n ∧ 0 ≤ 3*U a-W p-18*y ∧ 0 ≤ 6*y+5*U a-3*W p ∧
    (3*U a-W p-18*y)+3*(6*y+5*U a-3*W p) ≤ 2*n := by
  have := global h; omega
theorem equality (e : 9*U a=5*W p) :
    W p = 27*y ∧ 9*c = W p ∧ 2*c=z ∧ s=3*c ∧ tot h.ys j=0 := by
  have := h.first; have := h.second; have := accounting h; have := global h; omega
theorem corner (k0 : p=0) (k1 : a=94869589629) :
    c=1775106666 ∧ (z=3550213332 ∨ z=3550213331) ∧
    590000000 ≤ y := by
  have := h.first; have := h.second; have := accounting h; have := global h
  unfold W U T at *; omega
theorem refineCorner (k0 : p=0) (k1 : a=94869589629) :
    c=1775106666 ∧ tot h.ys de=0 ∧
    ((z=3550213332 ∧ s=5325319998 ∧ y=591702222 ∧ tot h.ys j ≤ 1) ∨
     (z=3550213331 ∧ s=5325319994 ∧ y=591702221 ∧ tot h.ys j=0)) := by
  have := corner h k0 k1
  have := h.second; have := accounting h
  unfold W U T at *; omega
theorem noNearby (k0 : p=0) (k1 : a=94869589629) :
    (y=591702222 ∨ y=591702221) ∧ (2*c=z → s=3*c) ∧ 3*c-s ≠ 1 ∧ 3*c-s ≠ 2 ∧ 3*c-s ≠ 3 := by
  have := refineCorner h k0 k1; omega
theorem zeroCap (k0 : p=0) (k1 : y=0) : a ≤ 94790696000 := by
  have := zeroTriangle h k1; unfold T at *; omega
theorem force (k1 : U a+2*r < 60*T ∨ U a+2*s-6*y < 60*T ∨
    3*U a-18*y < 60*T ∨ 5*U a+6*y < 180*T) : 0 < p := by
  have := pBounds h; omega
omit h
def polygon (n v t : Int) := 0 ≤ v ∧ v ≤ 4*n ∧ 0 ≤ t ∧ 3*v-9*n ≤ t ∧ 4*t ≤ 3*v
def ok (m : Nat) (v t : Int) := m < 512 ∧ conflict m=0 ∧ k m=v ∧ adj m=t
theorem single (v t : Int) (b : polygon 1 v t) : ∃ m, ok m v t := by
  unfold polygon at b
  have q : (v=0 ∧ t=0) ∨ (v=1 ∧ t=0) ∨ (v=2 ∧ t=0) ∨ (v=2 ∧ t=1) ∨
      (v=3 ∧ t=0) ∨ (v=3 ∧ t=1) ∨ (v=3 ∧ t=2) ∨ (v=4 ∧ t=3) := by omega
  rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨0, by unfold ok; decide⟩
  · exact ⟨1, by unfold ok; decide⟩
  · exact ⟨9, by unfold ok; decide⟩
  · exact ⟨5, by unfold ok; decide⟩
  · exact ⟨73, by unfold ok; decide⟩
  · exact ⟨37, by unfold ok; decide⟩
  · exact ⟨21, by unfold ok; decide⟩
  · exact ⟨85, by unfold ok; decide⟩
theorem cut (n : Nat) (v t : Int) (b : polygon (↑n + 1) v t) :
    ∃ x y, polygon 1 x y ∧ polygon n (v-x) (t-y) := by
  unfold polygon at *
  by_cases w : t ≥ 3
  · exact ⟨4,3,by omega⟩
  · exact ⟨min 3 v,t,by omega⟩
theorem fill (n : Nat) (v t : Int) (b : polygon n v t) :
    ∃ xs, validA xs ∧ xs.length=n ∧ tot xs k=v ∧ tot xs adj=t := by
  induction n generalizing v t with
  | zero =>
    refine ⟨[],by simp [validA],rfl,?_⟩
    unfold polygon at b
    simp [tot]; omega
  | succ n ih =>
    rw [Int.natCast_succ] at b
    obtain ⟨x,y,f,g⟩ := cut n v t b
    obtain ⟨m,hm,hh,e1,e2⟩ := single x y f
    obtain ⟨l,hv,hn,x1,y1⟩ := ih (v-x) (t-y) g
    refine ⟨m::l,?_,by simp [hn],?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hm,hh⟩
      · exact hv z hz
    · simp only [tot,List.map_cons,List.sum_cons] at x1 y1 ⊢; omega
theorem exactClosed (n : Nat) (v t : Int) : polygon n v t ↔
    ∃ xs, validA xs ∧ xs.length=n ∧ tot xs k=v ∧ tot xs adj=t := by
  constructor
  · exact fill n v t
  · rintro ⟨xs,hv,rfl,rfl,rfl⟩; exact closedList _ hv
#print axioms checkA
#print axioms localA
#print axioms checkB
#print axioms localB
#print axioms closedList
#print axioms cycleList
#print axioms accounting
#print axioms balance
#print axioms extra
#print axioms global
#print axioms pBounds
#print axioms recover
#print axioms interval
#print axioms zeroTriangle
#print axioms near
#print axioms equality
#print axioms corner
#print axioms refineCorner
#print axioms noNearby
#print axioms zeroCap
#print axioms force
#print axioms single
#print axioms cut
#print axioms fill
#print axioms exactClosed
end S613
