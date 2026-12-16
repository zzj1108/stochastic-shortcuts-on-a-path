import Rect16
set_option autoImplicit false
set_option maxHeartbeats 20000000
namespace LimitPath
noncomputable section
variable {a b c d s x y : ℝ} {m : D}

def cells16 (a b c d P Q R S T V : ℝ) : ℝ :=
  self16 a a+
  rect16 a (b-a) a (a+P) 0 P+
  rect16 a (c-b) (a+P) (a+Q) P Q+
  rect16 a (d-c) (a+Q) (a+R) Q R+
  rect16 a (1-d) (a+R) (a+(1-d+R)) R (1-d+R)+
  rect16 (b-a) a a 0 (a+P) P+
  self16 (b-a) P+
  rect16 (b-a) (c-b) P Q 0 S+
  rect16 (b-a) (d-c) Q R S T+
  rect16 (b-a) (1-d) R (1-d+R) T (1-d+T)+
  rect16 (c-b) a (a+P) P (a+Q) Q+
  rect16 (c-b) (b-a) P 0 Q S+
  self16 (c-b) S+
  rect16 (c-b) (d-c) S T 0 V+
  rect16 (c-b) (1-d) T (1-d+T) V (1-d+V)+
  rect16 (d-c) a (a+Q) Q (a+R) R+
  rect16 (d-c) (b-a) Q S R T+
  rect16 (d-c) (c-b) S 0 T V+
  self16 (d-c) V+
  rect16 (d-c) (1-d) V (1-d+V) 0 (1-d)+
  rect16 (1-d) a (a+R) R (a+(1-d+R)) (1-d+R)+
  rect16 (1-d) (b-a) R T (1-d+R) (1-d+T)+
  rect16 (1-d) (c-b) T V (1-d+T) (1-d+V)+
  rect16 (1-d) (d-c) V 0 (1-d+V) (1-d)+
  self16 (1-d) (1-d)

theorem tailL16 (n : Net m) (g : Empty16 m (-2) a) (l : 0≤a) (o : a≤x) (i : x≤1) :
    m 0 x=a+m a x := by
  have h:=n.exit16 g (by norm_num : (-2:ℝ)≤0) l (y:=x) (Or.inr o)
  rw [min_eq_right (by linarith only [n.ps.pos (-2) x,n.asc o,i] :
    a-0+m a x ≤ 0-(-2)+m (-2) x),sub_zero] at h
  exact h

theorem tailR16 (n : Net m) (g : Empty16 m d 3) (r : d≤1) (o : x≤d) (i : 0≤x) :
    m x 1=1-d+m x d := by
  have h:=n.exit16 g r (by norm_num : (1:ℝ)≤3) (y:=x) (Or.inl o)
  rw [min_eq_left (by linarith only [n.ps.pos 3 x,n.desc o,i] :
    1-d+m d x ≤ 3-1+m 3 x),n.ps.sym d x,n.ps.sym 1 x] at h
  exact h

theorem area16 {ι : Type} {w : ι → Edge} {k : List ι} (o : Order16 a b c d)
    (l : Blank16 w k (-2) a) (i : Blank16 w k a b) (j : Blank16 w k b c)
    (h : Blank16 w k c d) (r : Blank16 w k d 3) :
    let m:=metric w 0 k
    area m=cells16 a b c d (m a b) (m a c) (m a d) (m b c) (m b d) (m c d) := by
  let m:=metric w 0 k
  have n : Net m:=⟨good w k le_rfl,direct w 0 k⟩
  have cut:=n.area_cut o
  obtain ⟨ha,ab,bc,cd,hd⟩:=o
  have g0 := l.sub (by norm_num : (-2:ℝ)≤0) le_rfl
  have g1 := i
  have g2 := j
  have g3 := h
  have g4 := r.sub le_rfl (by norm_num : (1:ℝ)≤3)
  have e0 : 0≤a:=by linarith
  have h0 : a-0≤1:=by linarith
  have e1 : a≤b:=by linarith
  have h1 : b-a≤1:=by linarith
  have e2 : b≤c:=by linarith
  have h2 : c-b≤1:=by linarith
  have e3 : c≤d:=by linarith
  have h3 : d-c≤1:=by linarith
  have e4 : d≤1:=by linarith
  have h4 : 1-d≤1:=by linarith
  unfold band15 at cut
  rw [same16 g0 e0 h0,
    n.cross16 (vacant16 g0) (vacant16 g1) e0 e1 h1 (Or.inl (by linarith)),
    n.cross16 (vacant16 g0) (vacant16 g2) e0 e2 h2 (Or.inl (by linarith)),
    n.cross16 (vacant16 g0) (vacant16 g3) e0 e3 h3 (Or.inl (by linarith)),
    n.cross16 (vacant16 g0) (vacant16 g4) e0 e4 h4 (Or.inl (by linarith))] at cut
  rw [n.cross16 (vacant16 g1) (vacant16 g0) e1 e0 h0 (Or.inr (by linarith)),
    same16 g1 e1 h1,
    n.cross16 (vacant16 g1) (vacant16 g2) e1 e2 h2 (Or.inl (by linarith)),
    n.cross16 (vacant16 g1) (vacant16 g3) e1 e3 h3 (Or.inl (by linarith)),
    n.cross16 (vacant16 g1) (vacant16 g4) e1 e4 h4 (Or.inl (by linarith))] at cut
  rw [n.cross16 (vacant16 g2) (vacant16 g0) e2 e0 h0 (Or.inr (by linarith)),
    n.cross16 (vacant16 g2) (vacant16 g1) e2 e1 h1 (Or.inr (by linarith)),
    same16 g2 e2 h2,
    n.cross16 (vacant16 g2) (vacant16 g3) e2 e3 h3 (Or.inl (by linarith)),
    n.cross16 (vacant16 g2) (vacant16 g4) e2 e4 h4 (Or.inl (by linarith))] at cut
  rw [n.cross16 (vacant16 g3) (vacant16 g0) e3 e0 h0 (Or.inr (by linarith)),
    n.cross16 (vacant16 g3) (vacant16 g1) e3 e1 h1 (Or.inr (by linarith)),
    n.cross16 (vacant16 g3) (vacant16 g2) e3 e2 h2 (Or.inr (by linarith)),
    same16 g3 e3 h3,
    n.cross16 (vacant16 g3) (vacant16 g4) e3 e4 h4 (Or.inl (by linarith))] at cut
  rw [n.cross16 (vacant16 g4) (vacant16 g0) e4 e0 h0 (Or.inr (by linarith)),
    n.cross16 (vacant16 g4) (vacant16 g1) e4 e1 h1 (Or.inr (by linarith)),
    n.cross16 (vacant16 g4) (vacant16 g2) e4 e2 h2 (Or.inr (by linarith)),
    n.cross16 (vacant16 g4) (vacant16 g3) e4 e3 h3 (Or.inr (by linarith)),
    same16 g4 e4 h4] at cut

  rw [← show m=metric w 0 k from rfl] at cut
  have al (x : ℝ):=tailL16 n (vacant16 l) ha (x:=x)
  have ar (x : ℝ):=tailR16 n (vacant16 r) hd (x:=x)
  rw [n.ps.sym a 0,
    n.ps.sym b 0,
    n.ps.sym b a,
    n.ps.sym c 0,
    n.ps.sym c a,
    n.ps.sym c b,
    n.ps.sym d 0,
    n.ps.sym d a,
    n.ps.sym d b,
    n.ps.sym d c,
    n.ps.sym 1 0,
    n.ps.sym 1 a,
    n.ps.sym 1 b,
    n.ps.sym 1 c,
    n.ps.sym 1 d,
    al (x:=a) (by linarith) (by linarith),
    al (x:=b) (by linarith) (by linarith),
    al (x:=c) (by linarith) (by linarith),
    al (x:=d) (by linarith) (by linarith),
    al (x:=1) (by linarith) (by linarith),
    ar (x:=a) (by linarith) (by linarith),
    ar (x:=b) (by linarith) (by linarith),
    ar (x:=c) (by linarith) (by linarith),
    ar (x:=d) (by linarith) (by linarith)] at cut
  simp only [n.ps.zero,add_zero,sub_zero] at cut
  unfold cells16
  simp only [add_assoc] at cut ⊢
  exact cut
#print axioms area16
end
end LimitPath
