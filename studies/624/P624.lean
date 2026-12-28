import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S624
theorem disagreement (e f g x y n : Int) (a : e=g+x) (b : f=g+y) (c : n=x+y) :
    n=e+f-2*g := by omega
#print axioms disagreement
def sq (m : Int) := (m-28)*(m-28)
def mix (m : Int) := m*(56-m)
theorem split (m : Int) : mix m + sq m = 784 := by
  unfold mix sq
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm m (28:Int),Int.mul_comm m (56:Int)]
  omega
def valid (i : Nat) := let m : Int := 2*(i:Int)+1
  decide (55 ≤ mix m ∧ mix m ≤ 783 ∧ mix m%8=7)
theorem domain : (List.range 28).all valid = true := by decide +kernel
theorem oddBound (i : Nat) (h : i<28) : valid i=true :=
  List.all_eq_true.mp domain i (List.mem_range.mpr h)
def total (f : Int → Int) (L : List Int) := (L.map f).sum
theorem sumSplit (L : List Int) : total mix L + total sq L = 784*(L.length:Int) := by
  induction L with
  | nil => simp [total]
  | cons m L ih =>
    have h:=split m
    simp [total] at ih ⊢
    omega
theorem sumBounds (L : List Int) (h : ∀ m ∈ L, 55 ≤ mix m ∧ mix m ≤ 783 ∧ mix m%8=7) :
  55*(L.length:Int) ≤ total mix L ∧ total mix L ≤ 783*(L.length:Int) ∧
  (total mix L-7*(L.length:Int))%8=0 := by
  induction L with
  | nil => simp [total]
  | cons m L ih =>
    have a:=h m (by simp)
    have b:=ih (fun x hx => h x (by simp [hx]))
    simp [total] at b ⊢
    omega
theorem localCount (sqSum swaps negHex p a : Int)
  (op : negHex+sqSum=3192*784) (cell : swaps+3*p=1596*1540)
  (rel : a=swaps-negHex) : 3*p+a=sqSum-44688 := by omega
theorem globalCount (sqSum swaps negHex p a : Int)
  (op : negHex+2*sqSum=2*5187000*784) (cell : swaps+30*p=5187000*1540)
  (rel : a=swaps-negHex) : 30*p=2*sqSum-145236000-a := by omega
theorem lower (p s a u : Int) (h : 30*p=2*s-145236000-a)
  (ha : a≤u) (hs : 145236000+u<2*s) : 1≤p := by omega
#print axioms split
#print axioms domain
#print axioms oddBound
#print axioms sumSplit
#print axioms sumBounds
#print axioms localCount
#print axioms globalCount
#print axioms lower
end S624
