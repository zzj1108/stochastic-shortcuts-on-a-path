import Std
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
namespace S619
-- Consecutive neighbours read x,d,b,c and c,d,b,y.
theorem sixth {α : Type} (pred : α → α → α → α → Prop)
    (flip : ∀ {x d b c}, pred x d b c → pred c d b x)
    (unique : ∀ {c d b x y}, pred c d b x → pred c d b y → x=y)
    {x d b c y : α} (h : pred x d b c) (k : pred c d b y) : x=y :=
  unique (flip h) k
def pent : List Nat := [62,229,331,789,1577,1171,2438,3170,2636,3352,2736,1984]
def quad : List Nat := [30,53,43,53,43,30]
def ok (m : Nat) (xs : List Nat) : Bool :=
  match xs with
  | [] => true
  | _ => (List.range xs.length).all fun j => !(m.testBit j) || (m &&& xs[j]!) == 0
def pop (n m : Nat) : Nat := ((List.range n).filter fun j => m.testBit j).length
def test (xs : List Nat) (k m : Nat) :=
   !(ok m xs) || decide (pop xs.length m ≤ k)
theorem cap5 : (List.range 4096).all (test pent 3) = true := by decide +kernel
theorem cap4 : (List.range 64).all (test quad 2) = true := by decide +kernel
theorem five (m : Nat) (h : m<4096) (v : ok m pent=true) : pop pent.length m≤3 := by
  have u := List.all_eq_true.mp cap5 m (List.mem_range.mpr h)
  simpa [test,v] using u
theorem four (m : Nat) (h : m<64) (v : ok m quad=true) : pop quad.length m≤2 := by
  have u := List.all_eq_true.mp cap4 m (List.mem_range.mpr h)
  simpa [test,v] using u
theorem sharp5 : ∃ m, m<4096 ∧ ok m pent=true ∧ pop pent.length m=3 := by
  exact ⟨104,by decide⟩
theorem sharp4 : ∃ m, m<64 ∧ ok m quad=true ∧ pop quad.length m=2 := by
  exact ⟨33,by decide⟩
def valid (xs : List Nat) := ∀ m ∈ xs, m<4096 ∧ ok m pent=true
def branches (xs : List Nat) : Int := ↑((xs.map (pop pent.length)).sum)
theorem sumBound (xs : List Nat) (h : valid xs) : branches xs≤3*xs.length := by
  induction xs with
  | nil => simp [branches]
  | cons m ms ih =>
    have a := h m (by simp)
    have b := five m a.1 a.2
    have c := ih (fun j hj => h j (by simp [hj]))
    simp only [branches,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_succ] at c ⊢
    omega
def cells (xs : List Nat) : Int := 12*xs.length-branches xs
theorem minCells (xs : List Nat) (h : valid xs) (b : branches xs=55) :
    19≤xs.length ∧ 173≤cells xs := by
  have := sumBound xs h
  unfold cells; omega
def normal (xs : List (List Nat)) := ∀ s ∈ xs, valid s ∧ branches s=55
theorem globalCount (xs : List (List Nat)) (h : normal xs) :
    173*xs.length ≤ (xs.map cells).sum := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    have a := h s (by simp)
    have b := minCells s a.1 a.2
    have c := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ]
    omega
theorem bound (xs : List (List Nat)) (h : normal xs) (n : xs.length=5187000)
    (U H R V : Int) (sum : (xs.map cells).sum≤V) (k : U=2*R)
    (e : V=U-33378345000+4*H) : 17137848000 ≤ R+2*H := by
  have := globalCount xs h; omega
theorem edge (R H : Int) (e : R+2*H≥17137848000) (r : R=4754750004) :
    H≥6191548998 := by omega
#print axioms sixth
#print axioms cap5
#print axioms cap4
#print axioms five
#print axioms four
#print axioms sharp5
#print axioms sharp4
#print axioms sumBound
#print axioms minCells
#print axioms globalCount
#print axioms bound
#print axioms edge
def loss (b d c V Z K : Int) := 5*(b-c+880+2*d)+(935+d-c)+(2*V-Z)+(K+Z-5*b)+K
theorem perArray (b d c V Z K : Int) (hd : 0≤d) (hk : 0≤K)
    (x : 0≤b-c+880+2*d) (y : c≤935+d) (a : Z≤2*V) (v : 5*b≤K+Z) :
    1≤loss b d c V Z K+d := by unfold loss; omega
theorem perList (xs : List Int) (h : ∀ x ∈ xs, 1≤x) : (xs.length : Int)≤xs.sum := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    have a := h i (by simp); have b := ih (fun j hj => h j (by simp [hj]))
    simp only [List.sum_cons,List.length_cons,Int.natCast_succ]; omega
theorem universal (xs : List Int) (h : ∀ x ∈ xs, 1≤x) (n : xs.length=5187000)
    (H R P : Int) (v : xs.sum=4*R+8*H+720*P-68183115000) :
    17047075500≤R+2*H+180*P := by
  have := perList xs h; omega
#print axioms perArray
#print axioms perList
#print axioms universal
end S619
