import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S626
def pot : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,21504,96560,180914,274482,378432,492138,617310,752780,900800,1059660,1232154,1416030,1614624,1825142,2051462,2290248,2545920,2814600,3101250,3401450,3720704,4054050,4407534,4775652,5164992,5569508]
def value (s : Nat) := pot[s]?.getD 0
def w (s a : Nat) := (6859-271*(57-(s:Int)))*(a:Int)*((s:Int)-(a:Int))
def ok (s : Nat) := (List.range (s+1)).all fun a => decide (w s a+value (s-a)≤value s)
theorem valid : (List.range 58).all ok = true := by decide +kernel
theorem arc (s a : Nat) (h : s≤57) (hs : a≤s) : w s a+value (s-a)≤value s :=
 of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp valid s
  (List.mem_range.mpr (by omega))) a (List.mem_range.mpr (by omega)))
inductive Score : Nat → Int → Prop
| nil : Score 0 0
| add (s a : Nat) (v : Int) (step : a≤s) (rest : Score (s-a) v) : Score s (w s a+v)
theorem bound {s : Nat} {v : Int} (z : Score s v) (h : s≤57) : v≤value s := by
  induction z with
  | nil => decide
  | add s a v step _ ih =>
    have k:=arc s a h step
    have u:=ih (by omega)
    omega
theorem optimum {v : Int} (h : Score 57 v) : v≤6859*812 := by
  have k : value 57=6859*812 := by decide +kernel
  rw [← k]
  exact bound h (by decide)
theorem threshold (r f t : Int) (major : 6859*(1596-r)-271*t≤6859*812)
    (odd : t≤f) : 6859*r+271*f≥6859*784 := by omega
theorem finalIneq (r f p d : Int) (cost : r≤30*p+3*d)
    (lim : 6859*r+271*f≥6859*2548000) :
    205770*p+20577*d+271*f≥17476732000 := by omega
theorem exactPair : 6859*(1596-513)-271*6859=6859*812 := by decide
#print axioms valid
#print axioms arc
#print axioms bound
#print axioms optimum
#print axioms threshold
#print axioms finalIneq
#print axioms exactPair
end S626
