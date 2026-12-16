import Lines
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Ladder
variable {k t i j : ℤ} {a b : Line} {c d : Cut} {r : Region} {u v w z : Form}

theorem ge_sound (h : ge k a=true) (ht : k≤t) : 0≤a.atK t := by
  simp only [ge,Bool.and_eq_true,decide_eq_true_eq,Line.atK] at h
  unfold Line.atK;linarith [mul_le_mul_of_nonneg_left ht h.1,h.2]

theorem lower_sound (h : ge k (lower a b c)=true) (ht : k≤t)
    (l : a.atK t≤i) (m : i<b.atK t) : 0≤c.atX t i := by
  have f := ge_sound h ht
  unfold Line.atK at l m f;unfold Cut.atX
  by_cases s : c.x<0
  · simp only [lower,if_pos s] at f
    linarith [mul_le_mul_of_nonpos_left (show i≤b.k*t+b.c-1 by omega) s.le]
  · simp only [lower,if_neg s] at f
    linarith [mul_le_mul_of_nonneg_left l (not_lt.mp s)]

structure Inside (r : Region) (t i j : ℤ) : Prop where
  ht : r.start ≤ t
  left : r.a.atK t ≤ i
  right : i < r.b.atK t
  bot : r.c.atX t i ≤ j
  top : j < r.d.atX t i

theorem le_sound (h : le r u v=true) (s : Inside r t i j) : u.atXY t i j≤v.atXY t i j := by
  have f := lower_sound (c:=lowY r.c r.d (minus v u)) h s.ht s.left s.right
  have l := s.bot
  have m := s.top
  unfold Cut.atX at f l m;unfold Form.atXY
  by_cases b : v.y-u.y<0
  · simp only [lowY,minus,if_pos b] at f
    linarith [mul_le_mul_of_nonpos_left (show j≤r.d.k*t+r.d.x*i+r.d.c-1 by omega) b.le]
  · simp only [lowY,minus,if_neg b] at f
    linarith [mul_le_mul_of_nonneg_left l (not_lt.mp b)]

theorem best_sound (h : best r u v w=some z) (s : Inside r t i j) :
    min (u.atXY t i j) (min (v.atXY t i j) (w.atXY t i j))=z.atXY t i j := by
  unfold best at h
  split at h
  · next e =>
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
      cases h
      exact min_eq_left (le_min (le_sound p s) (le_sound q s))
  · split at h
    · next e =>
        obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
        cases h;rw [min_eq_left (le_sound q s),min_eq_right (le_sound p s)]
    · split at h
      · next e =>
          obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp e
          cases h;rw [min_eq_right (le_sound q s),min_eq_right (le_sound p s)]
      · contradiction

theorem insert_eval (a : Line) : (embed a).atXY t i j=a.atK t := by
  simp [embed,Form.atXY,Line.atK]
theorem join_eval (x y : Form) : (join x y).atXY t i j=x.atXY t i j+1+y.atXY t i j := by
  unfold join Form.atXY;dsimp;ring

theorem run_sound {es : Family} (h : run r es u v=some z) (s : Inside r t i j) :
    dist (net es t) (u.atXY t i j) (v.atXY t i j)=z.atXY t i j := by
  induction es generalizing u v z with
  | nil =>
    rw [run] at h
    simp only [net,List.map_nil,dist]
    split at h
    · next q =>
        cases h;rw [max_eq_right (by linarith [le_sound q s])]
        simp only [minus,Form.atXY];ring
    · split at h
      · next q =>
          cases h;rw [max_eq_left (by linarith [le_sound q s])]
          simp only [minus,Form.atXY];ring
      · contradiction
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [run,bind,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,l,hl,m,hm,g,hg,f,hf,eq⟩ := h
    have p := best_sound eq s
    rw [join_eval,join_eval,← ih hx,← ih hl,← ih hm,← ih hg,← ih hf,insert_eval,insert_eval] at p
    exact p
end Ladder
