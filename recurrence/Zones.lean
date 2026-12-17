import Hubs
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LimitPath
noncomputable section
def dt (e : Edge) := e.2-e.1-τ
def dz (e : Edge) := e.1+e.2-1
def lenG (e f : Edge) := |dt e-dt f|/2
def midG (e f : Edge) := |dz e-dz f|/2
def leftG (e f : Edge) := max 0 (|e.1-f.1|-under e f)
def rightG (e f : Edge) := max 0 (|e.2-f.2|-under e f)

structure Window (e f : Edge) (r : ℝ) : Prop where
  rn : 0≤r
  rs : r≤1/10
  u : NearEnd e r
  v : NearEnd f r

variable {e f : Edge} {r x y : ℝ}
theorem under_nn (e f : Edge) : 0≤under e f := le_min (abs_nonneg _) (abs_nonneg _)
theorem either (e f : Edge) {m n : ℝ} (h : |m|=|e.1-f.1|) (g : |n|=|e.2-f.2|) :
    |m|≤under e f ∨ |n|≤under e f := by
  rw [h,g,under];rcases le_total |e.1-f.1| |e.2-f.2| with l|l
  · exact Or.inl (min_eq_left l).symm.le
  · exact Or.inr (min_eq_right l).symm.le

def L (r x : ℝ) := x≤A-r
def I (r x : ℝ) := A+r≤x ∧ x≤1/2-r
def J (r x : ℝ) := 1/2+r≤x ∧ x≤B-r
def P (r x : ℝ) := B+r≤x

theorem hubL (h : NearEnd e r) (_hr : r≤1/10) (hx : L r x) : hub e x=e.1-x := by
  have t := basic
  obtain ⟨a,b⟩ := abs_le.mp h.1
  obtain ⟨c,d⟩ := abs_le.mp h.2
  unfold L at hx
  unfold hub
  rw [abs_of_nonpos (by linarith : x-e.1≤0)]
  have m : e.1-x ≤ |x-e.2| := by linarith [neg_le_abs (x-e.2)]
  rw [neg_sub]
  exact min_eq_left m

theorem hubI (h : NearEnd e r) (_hr : r≤1/10) (hx : I r x) : hub e x=x-e.1 := by
  have t := basic
  obtain ⟨a,b⟩ := abs_le.mp h.1
  obtain ⟨c,d⟩ := abs_le.mp h.2
  unfold I at hx
  unfold hub
  rw [abs_of_nonneg (by linarith : 0≤x-e.1)]
  have m : x-e.1 ≤ |x-e.2| := by linarith [neg_le_abs (x-e.2)]
  exact min_eq_left m

theorem hubJ (h : NearEnd e r) (_hr : r≤1/10) (hx : J r x) : hub e x=e.2-x := by
  have t := basic
  obtain ⟨a,b⟩ := abs_le.mp h.1
  obtain ⟨c,d⟩ := abs_le.mp h.2
  unfold J at hx
  unfold hub
  rw [abs_of_nonpos (by linarith : x-e.2≤0)]
  have m : e.2-x ≤ |x-e.1| := by linarith [le_abs_self (x-e.1)]
  rw [neg_sub]
  exact min_eq_right m

theorem hubP (h : NearEnd e r) (_hr : r≤1/10) (hx : P r x) : hub e x=x-e.2 := by
  have t := basic
  obtain ⟨a,b⟩ := abs_le.mp h.1
  obtain ⟨c,d⟩ := abs_le.mp h.2
  unfold P at hx
  unfold hub
  rw [abs_of_nonneg (by linarith : 0≤x-e.2)]
  have m : x-e.2 ≤ |x-e.1| := by linarith [le_abs_self (x-e.1)]
  exact min_eq_right m

theorem zoneLL (w : Window e f r) (hx : L r x) (hy : L r y) :
    save e f x y=0 := by
  rw [via_two w.u w.v w.rs,hubL w.u w.rs hx,hubL w.u w.rs hy,
    hubL w.v w.rs hx,hubL w.v w.rs hy]
  have t := basic
  have u := w.rn
  have a := abs_le.mp w.u.1
  have b := abs_le.mp w.v.1
  have c := abs_le.mp w.u.2
  have g := abs_le.mp w.v.2
  unfold L at hx
  unfold L at hy
  apply idle _ _ _ _ (under_nn _ _) <;> rw [abs_le] <;> constructor <;> linarith

theorem zoneII (w : Window e f r) (hx : I r x) (hy : I r y) :
    save e f x y=0 := by
  rw [via_two w.u w.v w.rs,hubI w.u w.rs hx,hubI w.u w.rs hy,
    hubI w.v w.rs hx,hubI w.v w.rs hy]
  have t := basic
  have u := w.rn
  have a := abs_le.mp w.u.1
  have b := abs_le.mp w.v.1
  have c := abs_le.mp w.u.2
  have g := abs_le.mp w.v.2
  unfold I at hx
  unfold I at hy
  apply idle _ _ _ _ (under_nn _ _) <;> rw [abs_le] <;> constructor <;> linarith

theorem zoneJJ (w : Window e f r) (hx : J r x) (hy : J r y) :
    save e f x y=0 := by
  rw [via_two w.u w.v w.rs,hubJ w.u w.rs hx,hubJ w.u w.rs hy,
    hubJ w.v w.rs hx,hubJ w.v w.rs hy]
  have t := basic
  have u := w.rn
  have a := abs_le.mp w.u.1
  have b := abs_le.mp w.v.1
  have c := abs_le.mp w.u.2
  have g := abs_le.mp w.v.2
  unfold J at hx
  unfold J at hy
  apply idle _ _ _ _ (under_nn _ _) <;> rw [abs_le] <;> constructor <;> linarith

theorem zonePP (w : Window e f r) (hx : P r x) (hy : P r y) :
    save e f x y=0 := by
  rw [via_two w.u w.v w.rs,hubP w.u w.rs hx,hubP w.u w.rs hy,
    hubP w.v w.rs hx,hubP w.v w.rs hy]
  have t := basic
  have u := w.rn
  have a := abs_le.mp w.u.1
  have b := abs_le.mp w.v.1
  have c := abs_le.mp w.u.2
  have g := abs_le.mp w.v.2
  unfold P at hx
  unfold P at hy
  apply idle _ _ _ _ (under_nn _ _) <;> rw [abs_le] <;> constructor <;> linarith

theorem zoneLI (w : Window e f r) (hx : L r x) (hy : I r y) :
    save e f x y=leftG e f := by
  rw [via_two w.u w.v w.rs,hubL w.u w.rs hx,hubI w.u w.rs hy,
    hubL w.v w.rs hx,hubI w.v w.rs hy]
  have t := basic
  have u := w.rn
  have a := abs_le.mp w.u.1
  have b := abs_le.mp w.v.1
  have c := abs_le.mp w.u.2
  have g := abs_le.mp w.v.2
  unfold L at hx
  unfold I at hy
  rw [abs_of_nonpos (by linarith : x-y≤0)]
  rw [through_same (by ring) (by ring) (under_nn _ _)]
  unfold leftG
  rw [show (e.1-x)-(f.1-x)=e.1-f.1 by ring]

theorem zoneJP (w : Window e f r) (hx : J r x) (hy : P r y) :
    save e f x y=rightG e f := by
  rw [via_two w.u w.v w.rs,hubJ w.u w.rs hx,hubP w.u w.rs hy,
    hubJ w.v w.rs hx,hubP w.v w.rs hy]
  have t := basic
  have u := w.rn
  have a := abs_le.mp w.u.1
  have b := abs_le.mp w.v.1
  have c := abs_le.mp w.u.2
  have g := abs_le.mp w.v.2
  unfold J at hx
  unfold P at hy
  rw [abs_of_nonpos (by linarith : x-y≤0)]
  rw [through_same (by ring) (by ring) (under_nn _ _)]
  unfold rightG
  rw [show (e.2-x)-(f.2-x)=e.2-f.2 by ring]

theorem zoneLJ (w : Window e f r) (hx : L r x) (hy : J r y) :
    save e f x y=midG e f := by
  rw [via_two w.u w.v w.rs,hubL w.u w.rs hx,hubJ w.u w.rs hy,
    hubL w.v w.rs hx,hubJ w.v w.rs hy]
  have t := basic
  have u := w.rn
  have a := abs_le.mp w.u.1
  have b := abs_le.mp w.v.1
  have c := abs_le.mp w.u.2
  have g := abs_le.mp w.v.2
  unfold L at hx
  unfold J at hy
  rw [abs_of_nonpos (by linarith : x-y≤0)]
  have m : |(e.1-x)-(f.1-x)|=|e.1-f.1| := by
    rw [show (e.1-x)-(f.1-x)=e.1-f.1 by ring]
  have n : |(e.2-y)-(f.2-y)|=|e.2-f.2| := by
    rw [show (e.2-y)-(f.2-y)=e.2-f.2 by ring]
  rw [short (by linarith) (by linarith) (under_nn _ _) (either _ _ m n)]
  unfold midG
  rw [show (e.1-x)-(f.1-x)+((e.2-y)-(f.2-y))=(dz e-dz f) by unfold dz;ring]

theorem zoneIP (w : Window e f r) (hx : I r x) (hy : P r y) :
    save e f x y=midG e f := by
  rw [via_two w.u w.v w.rs,hubI w.u w.rs hx,hubP w.u w.rs hy,
    hubI w.v w.rs hx,hubP w.v w.rs hy]
  have t := basic
  have u := w.rn
  have a := abs_le.mp w.u.1
  have b := abs_le.mp w.v.1
  have c := abs_le.mp w.u.2
  have g := abs_le.mp w.v.2
  unfold I at hx
  unfold P at hy
  rw [abs_of_nonpos (by linarith : x-y≤0)]
  have m : |(x-e.1)-(x-f.1)|=|e.1-f.1| := by
    rw [show (x-e.1)-(x-f.1)=-(e.1-f.1) by ring,abs_neg]
  have n : |(y-e.2)-(y-f.2)|=|e.2-f.2| := by
    rw [show (y-e.2)-(y-f.2)=-(e.2-f.2) by ring,abs_neg]
  rw [short (by linarith) (by linarith) (under_nn _ _) (either _ _ m n)]
  unfold midG
  rw [show (x-e.1)-(x-f.1)+((y-e.2)-(y-f.2))=-(dz e-dz f) by unfold dz;ring,abs_neg]

theorem zoneLP (w : Window e f r) (hx : L r x) (hy : P r y) :
    save e f x y=lenG e f := by
  rw [via_two w.u w.v w.rs,hubL w.u w.rs hx,hubP w.u w.rs hy,
    hubL w.v w.rs hx,hubP w.v w.rs hy]
  have t := basic
  have u := w.rn
  have a := abs_le.mp w.u.1
  have b := abs_le.mp w.v.1
  have c := abs_le.mp w.u.2
  have g := abs_le.mp w.v.2
  unfold L at hx
  unfold P at hy
  rw [abs_of_nonpos (by linarith : x-y≤0)]
  have m : |(e.1-x)-(f.1-x)|=|e.1-f.1| := by
    rw [show (e.1-x)-(f.1-x)=e.1-f.1 by ring]
  have n : |(y-e.2)-(y-f.2)|=|e.2-f.2| := by
    rw [show (y-e.2)-(y-f.2)=-(e.2-f.2) by ring,abs_neg]
  rw [short (by linarith [w.rs]) (by linarith [w.rs]) (under_nn _ _) (either _ _ m n)]
  unfold lenG
  rw [show (e.1-x)-(f.1-x)+((y-e.2)-(y-f.2))=-(dt e-dt f) by unfold dt;ring,abs_neg]

theorem zoneIJnear (w : Window e f r) (hx : I r x) (hy : J r y) (d : y-x≤H-r) :
    save e f x y=0 := by
  rw [via_two w.u w.v w.rs,hubI w.u w.rs hx,hubJ w.u w.rs hy,
    hubI w.v w.rs hx,hubJ w.v w.rs hy]
  have t := basic
  have u := w.rn
  have a := abs_le.mp w.u.1
  have b := abs_le.mp w.v.1
  have c := abs_le.mp w.u.2
  have g := abs_le.mp w.v.2
  unfold I at hx
  unfold J at hy
  apply idle _ _ _ _ (under_nn _ _) <;> rw [abs_le] <;> constructor <;> linarith

theorem zoneIJfar (w : Window e f r) (hx : I r x) (hy : J r y) (d : H+r≤y-x) :
    save e f x y=lenG e f := by
  rw [via_two w.u w.v w.rs,hubI w.u w.rs hx,hubJ w.u w.rs hy,
    hubI w.v w.rs hx,hubJ w.v w.rs hy]
  have t := basic
  have u := w.rn
  have a := abs_le.mp w.u.1
  have b := abs_le.mp w.v.1
  have c := abs_le.mp w.u.2
  have g := abs_le.mp w.v.2
  unfold I at hx
  unfold J at hy
  rw [abs_of_nonpos (by linarith : x-y≤0)]
  have m : |(x-e.1)-(x-f.1)|=|e.1-f.1| := by
    rw [show (x-e.1)-(x-f.1)=-(e.1-f.1) by ring,abs_neg]
  have n : |(e.2-y)-(f.2-y)|=|e.2-f.2| := by
    rw [show (e.2-y)-(f.2-y)=e.2-f.2 by ring]
  rw [short (by linarith) (by linarith) (under_nn _ _) (either _ _ m n)]
  unfold lenG
  rw [show (x-e.1)-(x-f.1)+((e.2-y)-(f.2-y))=(dt e-dt f) by unfold dt;ring]
end
end LimitPath
