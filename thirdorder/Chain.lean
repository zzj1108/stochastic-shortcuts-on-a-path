import ProfileMain
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y : ℝ} {m : D}

/-- To the right of the last opened endpoint, the distance correction
    depends only on the starting point. -/
def TailFree (m : D) (b : ℝ) :=
  ∀ x y, b≤y → m x y-base x y=m x b-base x b

theorem free_base (b : ℝ) : TailFree base b := by
  intro x y _;ring

theorem solo_tail (h : b≤c) : TailFree (onlyEdge (b,c)) c := by
  intro x y hy
  have g (z : ℝ) (hz : c≤z) :
      onlyEdge (b,c) x z-base x z = -max 0 (c-x-|x-b|) := by
    have t := ray_split h x z
    unfold ray at t
    rw [abs_of_nonpos (by linarith : c-z≤0),
      max_eq_left (show 1-z-(1-x)-|1-x-(1-c)|-|1-b-(1-z)|≤0 by
        linarith [le_abs_self (1-b-(1-z)),neg_le_abs (1-x-(1-c))]),
      show z-x-|x-b|- -(c-z)=c-x-|x-b| by ring] at t
    linarith only [t]
  rw [g y hy,g c le_rfl]

theorem beyond (t : Pseudo m) (h : TailFree m b) (hx : b≤x) (hy : b≤y) :
    m x y=base x y := by
  have a:=h b x hx
  rw [t.zero,initial.zero,t.sym b x,initial.sym b x] at a
  linarith only [a,h x y hy]

theorem on_left (t : Pseudo m) (h : TailFree m b) (k : b≤c) (hx : x≤b) (hy : y≤b) :
    ins m 0 b c x y=m x y := by
  have l (z : ℝ) (hz : z≤b) : m z b ≤ m z c := by
    have g:=h z c k
    unfold base at g
    rw [abs_of_nonpos (sub_nonpos.mpr (hz.trans k)),abs_of_nonpos (sub_nonpos.mpr hz)] at g
    linarith
  unfold ins
  rw [min_eq_left]
  apply le_min
  · linarith only [l y hy,t.sym c y,t.sym b y,t.tri x b y]
  · linarith only [l x hx,t.tri x b y]

theorem across (t : Pseudo m) (h : TailFree m b) (k : b≤c) (hy : b≤y) :
    ins m 0 b c x y = onlyEdge (b,c) x y+(m x b-base x b) := by
  have a:=sub_eq_iff_eq_add.mp (h x y hy)
  have z:=sub_eq_iff_eq_add.mp (h x c k)
  have q:=beyond t h k hy
  have l:=beyond t h le_rfl hy
  change min (m x y) (min (m x b+0+m c y) (m x c+0+m b y))=
    min (base x y) (min (base x b+0+base c y) (base x c+0+base b y))+(m x b-base x b)
  rw [a,z,q,l,min_add,min_add]
  congr 1
  · ring
  · congr 1 <;> ring

theorem join_line (t : Pseudo m) (h : TailFree m b) (k : b≤c) (x y : ℝ) :
    ins m 0 b c x y=m x y+onlyEdge (b,c) x y-base x y := by
  rcases le_total b y with hy|hy
  · rw [across t h k hy];linarith only [h x y hy]
  rcases le_total b x with hx|hx
  · rw [(inserted t le_rfl b c).sym,across t h k hx,t.sym x y,initial.sym x y]
    change _=m y x+ins base 0 b c x y-base y x
    rw [(inserted initial le_rfl b c).sym x y]
    change _=m y x+onlyEdge (b,c) y x-base y x
    linarith only [h y x hx]
  · rw [on_left t h k hx hy]
    change _=m x y+ins base 0 b c x y-base x y
    rw [on_left initial (free_base b) k hx hy];ring

theorem tail_next (t : Pseudo m) (h : TailFree m b) (k : b≤c) : TailFree (ins m 0 b c) c := by
  intro x y hy
  rw [join_line t h k,join_line t h k]
  linarith only [h x y (k.trans hy),h x c k,solo_tail k x y hy]

theorem change_hub (t : Pseudo m) (z : m a b≤0) (c : ℝ) : ins m 0 a c=ins m 0 b c := by
  have h (x : ℝ) : m a x=m b x := by
    linarith only [t.tri a b x,t.tri b a x,t.sym a b,z]
  funext x y
  unfold ins
  rw [t.sym x a,h x,h y,t.sym x b]

theorem integral_join {f g l : ℝ→ℝ} (u : Continuous f) (v : Continuous g) (w : Continuous l) :
    unit (fun x=>f x+g x-l x)=unit f+unit g-unit l := by
  unfold unit
  rw [intervalIntegral.integral_sub ((u.add v).intervalIntegrable _ _) (w.intervalIntegrable _ _),
    intervalIntegral.integral_add (u.intervalIntegrable _ _) (v.intervalIntegrable _ _)]

theorem join_area (t : Pseudo m) (r : Regular m) (h : TailFree m b) (k : b≤c) :
    area (ins m 0 b c)=area m+single (b,c)-area base := by
  have g (x : ℝ) : unit (ins m 0 b c x)=unit (m x)+unit (onlyEdge (b,c) x)-unit (base x) := by
    rw [show ins m 0 b c x=_ from funext (join_line t h k x)]
    exact integral_join (r.row x).cont ((edge_reg (b,c)).row x).cont (line_reg.row x).cont
  unfold area single
  simp only [g]
  exact integral_join r.rows.cont (edge_reg (b,c)).rows.cont line_reg.rows.cont
#print axioms join_line
#print axioms join_area
end
end LimitPath
