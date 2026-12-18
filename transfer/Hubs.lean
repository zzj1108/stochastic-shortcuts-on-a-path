import SpreadMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LimitPath
noncomputable section
def A : ℝ := (1-τ)/2
def B : ℝ := (1+τ)/2
def H : ℝ := τ/2
def NearEnd (e : Edge) (r : ℝ) := |e.1-A|≤r ∧ |e.2-B|≤r
def hub (e : Edge) (x : ℝ) := min |x-e.1| |x-e.2|
def two (e f : Edge) := ins (onlyEdge e) 0 f.1 f.2
def save (e f : Edge) (x y : ℝ) :=
  (onlyEdge e x y+onlyEdge f x y)/2-two e f x y
def under (e f : Edge) := min |e.1-f.1| |e.2-f.2|
def bonus (d a b c g k : ℝ) :=
  (min d (a+b)+min d (c+g))/2 -
  min (min d (a+b)) (min c (a+k)+min g (b+k))

theorem basic : 1/5≤A ∧ A≤21/100 ∧ 29/100≤H ∧ H≤3/10 ∧ A+H=1/2 ∧ B=1/2+H ∧ A+B=1 := by
  unfold A B H
  have h := tau_bounds
  exact ⟨by linarith,by linarith,by linarith,by linarith,by ring,by ring,by ring⟩

theorem via_hub {d : D} (h : Pseudo d) (a b x y : ℝ) :
    ins d 0 a b x y=min (d x y) (min (d x a) (d x b)+min (d y a) (d y b)) := by
  unfold ins
  rw [h.sym a y,h.sym b y,add_zero,add_zero,min_add,add_min,add_min]
  have u : d x y≤d x a+d y a := by rw [h.sym y a];exact h.tri .. 
  have v : d x y≤d x b+d y b := by rw [h.sym y b];exact h.tri ..
  conv_rhs => rw [← min_assoc,← min_assoc (d x y),min_eq_left u,min_comm (d x b+d y a),← min_assoc]
  have l := (min_le_left (d x y) (d x a + d y b)).trans v
  rw [min_eq_left l,min_assoc]

theorem solo (e : Edge) (x y : ℝ) :
    onlyEdge e x y=min |x-y| (hub e x +hub e y) := via_hub initial _ _ _ _

theorem through {e f : Edge} {r : ℝ} (u : NearEnd e r) (v : NearEnd f r) (hr : r≤1/10)
    (x : ℝ) : min (onlyEdge e x f.1) (onlyEdge e x f.2)=min (hub f x) (hub e x+under e f) := by
  rcases basic with ⟨h1,h2,h3,h4,h5,h6,h7⟩
  obtain ⟨a,b⟩ := abs_le.mp u.1
  obtain ⟨c,d⟩ := abs_le.mp u.2
  obtain ⟨g,h⟩ := abs_le.mp v.1
  obtain ⟨i,j⟩ := abs_le.mp v.2
  have p : hub e f.1=|e.1-f.1| := by
    unfold hub;rw [abs_sub_comm e.1]
    exact min_eq_left (abs_le.mpr ⟨by linarith [neg_le_abs (f.1-e.2)],by linarith [neg_le_abs (f.1-e.2)]⟩)
  have q : hub e f.2=|e.2-f.2| := by
    unfold hub;rw [abs_sub_comm e.2]
    exact min_eq_right (abs_le.mpr ⟨by linarith [le_abs_self (f.2-e.1)],by linarith [le_abs_self (f.2-e.1)]⟩)
  rw [solo,solo,p,q,under,add_min]
  unfold hub
  simp only [min_left_comm,min_comm,min_assoc]

theorem via_two {e f : Edge} {r : ℝ} (u : NearEnd e r) (v : NearEnd f r) (hr : r≤1/10)
    (x y : ℝ) :
    save e f x y=bonus |x-y| (hub e x) (hub e y) (hub f x) (hub f y) (under e f) := by
  unfold save two
  rw [via_hub (d:=onlyEdge e) (inserted initial le_rfl _ _),through u v hr,through u v hr,solo,solo]
  rfl

theorem sym_save (e f : Edge) (x y : ℝ) : save e f x y=save e f y x := by
  have h : Pseudo (onlyEdge e) := inserted initial le_rfl _ _
  have g : Pseudo (onlyEdge f) := inserted initial le_rfl _ _
  have t : Pseudo (two e f) := inserted h le_rfl _ _
  unfold save;rw [h.sym x y,g.sym x y,t.sym x y]

variable {d a b c g k : ℝ}
theorem idle (i : d≤a+b) (j : d≤c+g) (l : d≤c+b) (m : d≤a+g) (q : 0≤k) :
    bonus d a b c g k=0 := by
  have h : d≤min c (a+k)+min g (b+k) := by
    rw [min_add,add_min,add_min];exact le_min (le_min j (by linarith)) (le_min (by linarith) (by linarith))
  unfold bonus
  rw [min_eq_left i,min_eq_left j,min_eq_left h];ring

theorem short (i : a+b≤d) (j : c+g≤d) (q : 0≤k)
    (p : |a-c|≤k ∨ |b-g|≤k) :
    bonus d a b c g k=|(a-c)+(b-g)|/2 := by
  have r : min (a+b) (min c (a+k)+min g (b+k))=min (a+b) (c+g) := by
    rw [min_add,add_min,add_min]
    have e := min_le_left (a+b) (c+g)
    have f := min_le_right (a+b) (c+g)
    apply le_antisymm
    · exact le_min (min_le_left ..) ((min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..)))
    · rcases p with h|h <;> have t:=abs_le.mp h <;>
        exact le_min e (le_min (le_min f (by linarith)) (le_min (by linarith) (by linarith)))
  unfold bonus
  rw [min_eq_right i,min_eq_right j,r]
  rcases le_total (a+b) (c+g) with h|h
  · rw [min_eq_left h,abs_of_nonpos (by linarith : (a-c)+(b-g)≤0)];ring
  · rw [min_eq_right h,abs_of_nonneg (by linarith : 0≤(a-c)+(b-g))];ring

theorem through_same (i : a+b=d) (j : c+g=d) (q : 0≤k) :
    bonus d a b c g k=max 0 (|a-c|-k) := by
  unfold bonus
  rw [i,j,min_self,min_add,add_min,add_min,j]
  rcases le_total 0 (a-c) with h|h
  · rw [abs_of_nonneg h]
    by_cases l : a-c≤k
    · have t : d≤min (min d (c+(b+k))) (min (a+k+g) (a+k+(b+k))) :=
        le_min (le_min le_rfl (by linarith)) (le_min (by linarith) (by linarith))
      rw [min_eq_left t,max_eq_left (by linarith : a-c-k≤0)];ring
    · rw [min_eq_right (by linarith : c+(b+k)≤d),min_eq_left (le_min
        (by linarith : c+(b+k)≤a+k+g) (by linarith)),min_eq_right (by linarith : c+(b+k)≤d),
        max_eq_right (by linarith : 0≤a-c-k)];linarith
  · rw [abs_of_nonpos h]
    by_cases l : c-a≤k
    · have t : d≤min (min d (c+(b+k))) (min (a+k+g) (a+k+(b+k))) :=
        le_min (le_min le_rfl (by linarith)) (le_min (by linarith) (by linarith))
      rw [min_eq_left t,max_eq_left (by linarith : -(a-c)-k≤0)];ring
    · rw [min_eq_left (by linarith : d≤c+(b+k)),min_eq_left (by linarith : a+k+g≤a+k+(b+k)),
        min_eq_right (by linarith : a+k+g≤d),min_eq_right (by linarith : a+k+g≤d),
        max_eq_right (by linarith : 0≤ -(a-c)-k)];linarith
end
end LimitPath
