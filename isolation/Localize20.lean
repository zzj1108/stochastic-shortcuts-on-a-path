import Localize19
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

/-- Regret measured relative to the opening probability. -/
def Near20 (w : Trio) (p e : ℝ) :=
 w ∈ box 3 ∧ ∀ v∈box 3, energy w p ≤ energy v p + p*e

def Admiss20 (w : Trio) (p : ℝ) := Near20 w p (1/5000000)
theorem prob20 {p : ℝ} (h : prob16 p) : Prob p := ⟨by linarith [h.1],by linarith [h.2]⟩
theorem flip20 {w : Trio} {p e : ℝ} (h : Near20 w p e) : Near20 (flipped w) p e := by
 refine ⟨?_,fun v hv=>by rw [flip_energy]; exact h.2 v hv⟩
 apply mem_of_valid
 intro i
 obtain ⟨a,b,c⟩ := valid_of_mem h.1 i
 simp only [valid,flipped,flipEdge]
 exact ⟨by linarith,by linarith,by linarith⟩

def near20 (z x : ℝ) := |x-z|≤1525/100000
def region20 (a b c d : ℝ) :=
 near20 (174771/1000000) a ∧ near20 (281289/1000000) b ∧
 near20 (681191/1000000) c ∧ near20 (832689/1000000) d ∧ b-a+14/1000≤d-c
def zone20 (a b c d x y : ℝ) := region20 a b c d ∧
 |x-a|≤56/10000 ∧ |y-d|≤56/10000
def Inside20 (w : Trio) := ∃ i j k : Fin 3, Order3 i j k ∧ ∃ a b c d x y : ℝ,
 zone20 a b c d x y ∧ Matching (layout16 a b c d x y) w i j k
theorem order20 {a b c d : ℝ} (g : region20 a b c d) : shortLeft a b c d := by
 simp only [region20,near20,abs_le] at g
 unfold shortLeft Ordered4
 repeat' first | constructor | linarith
theorem strict20 {a b c d : ℝ} (g : region20 a b c d) :
 0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<1 ∧ b-a<d-c := by
 simp only [region20,near20,abs_le] at g
 repeat' first | constructor | linarith

namespace Audit18
variable {a b c d e f p : ℝ} {v : V} {w : Trio} {s t : Cub} {x y k : ℤ} {bad : Bool}
theorem cap20 {m : ℝ} (hp : prob16 p) (hw : Admiss20 w p) (h : limit19 w m) : m≤1395000000 := by
 obtain ⟨g0,g1,g2,h2,h3,h4⟩:=trials19
 obtain ⟨i,j,k,r,s⟩:=h
 have cmp (v : Trial15) (a b : ℝ) (l : a/100≤p) (u : p≤b/100) (o : a<b)
    (x : m-1350000000≤price19 a a w-price19 a a v.plan)
    (y : m-1350000000≤price19 a b w-price19 a b v.plan)
    (z : m-1350000000≤price19 b b w-price19 b b v.plan) : m≤1395000000 := by
   let f := (192*10^12:ℝ)
   have t : m-1350000000 ≤ mix19 p p (f*(S w-S v.plan)) (f*(T w-T v.plan)) (f*(U w-U v.plan)) := by
     apply controls19 l u (by linarith)
     all_goals unfold price19 at x y z; unfold mix19 at x y z ⊢; dsimp only [f]; linarith only [x,y,z]
   have zero : curve (S w-S v.plan) (T w-T v.plan) (U w-U v.plan) p ≤ 1/5000000 := by
     apply le_of_mul_le_mul_left _ (show 0<p by linarith [hp.1])
     rw [← profile]
     linarith only [hw.2 _ v.valid]
   unfold curve at zero
   unfold mix19 at t
   dsimp only [f] at t
   linarith only [zero,t]
 rcases le_total p (25/100) with a|a
 · apply cmp lo19 24 25 (by linarith [hp.1]) a (by norm_num) <;> linarith only [i,j,k,g0,g1,g2]
 · apply cmp hi19 25 26 a (by linarith [hp.2]) (by norm_num) <;> linarith only [k,r,s,h2,h3,h4]

theorem exclusion20 (g : p7.val v=1) (hp : prob16 p) (hw : Admiss20 w p)
 (h : limit19 w ((fee19 true).val v)) : False := by
 have q:=cap20 hp hw h
 norm_num [fee19,Cub.val,g] at q

theorem close20 {l m n : ℝ} (co : Coords (vec a b c d e f l m n) a b c d e f)
 (hp : prob16 p) (hw : Admiss20 w p)
 (h : limit19 w ((fee19 false).val (vec a b c d e f l m n))) :
 6*penaltyR a b c d e f+250000000000*((b-a)+(f-e))≤1395000000 := by
 have q:=cap20 hp hw h
 change (Cub.add (.sc 6 penalty) (.sc 250000000000 spreadC19)).val (vec a b c d e f l m n) ≤ 1395000000 at q
 simp only [Cub.val,spreadC19,Lin.val,penV co,co.2.2.2.2.2.2] at q
 push_cast at q
 rw [show vec a b c d e f l m n 1=b-a from rfl,
     show vec a b c d e f l m n 5=f-e from rfl] at q
 linarith only [q]

theorem patch20 {i j x0 y0 : ℝ}
 (g : 6*penaltyR i a b c d j+250000000000*(|x0-a|+|y0-d|)≤1395000000) :
 zone20 a b c d x0 y0 := by
 unfold penaltyR at g
 have nn : 0≤(1000000*i-174771)^2+(1000000*a-174771)^2+(1000000*b-281289)^2+
   (1000000*c-681191)^2+(1000000*d-832689)^2+(1000000*j-832689)^2 := by positivity
 have hx := abs_nonneg (x0-a)
 have hy := abs_nonneg (y0-d)
 have m : (1000000*a-174771)^2+(1000000*b-281289)^2+
   (1000000*c-681191)^2+(1000000*d-832689)^2≤232500000 := by
   linarith only [g,hx,hy,sq_nonneg (1000000*i-174771),sq_nonneg (1000000*j-832689)]
 have step (z r : ℝ) (p : (1000000*z-r)^2≤232500000) : near20 (r/1000000) z := by
   have u : |1000000*z-r|≤15250 := by
     rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤15250),sq_abs]
     linarith only [p]
   rw [near20,abs_le]
   rw [abs_le] at u
   constructor <;> linarith only [u]
 refine ⟨⟨step _ _ ?_,step _ _ ?_,step _ _ ?_,step _ _ ?_,?_⟩,by linarith only [nn,g,hy],by linarith only [nn,g,hx]⟩
 all_goals linarith only [m,sq_nonneg (1000000*a-174771),sq_nonneg (1000000*b-281289),
   sq_nonneg (1000000*c-681191),sq_nonneg (1000000*d-832689),
   sq_nonneg (1000000*a-174771+7625),sq_nonneg (1000000*b-281289-7625),
   sq_nonneg (1000000*c-681191-7625),sq_nonneg (1000000*d-832689+7625)]
end Audit18
end
end LimitPath
