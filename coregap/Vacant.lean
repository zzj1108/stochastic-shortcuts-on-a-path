import Single
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def out16 (a b x : ℝ) := x≤a ∨ b≤x
def Empty16 (m : D) (a b : ℝ) :=
  ∀ x y,a≤x → x≤b → out16 a b y →
    min (x-a+m a y) (b-x+m b y) ≤ m x y

theorem clear16 (a b : ℝ) : Empty16 base a b := by
  intro x y l r h
  unfold base
  rcases h with t|t
  · rw [abs_of_nonneg (by linarith : 0≤a-y),abs_of_nonneg (by linarith : 0≤x-y)]
    apply min_le_of_left_le;linarith
  · rw [abs_of_nonpos (by linarith : b-y≤0),abs_of_nonpos (by linarith : x-y≤0)]
    apply min_le_of_right_le;linarith

theorem Empty16.add (h : Empty16 m a b) (i : out16 a b c) (j : out16 a b d) :
    Empty16 (ins m 0 c d) a b := by
  intro x y l r t
  have chain (z k : ℝ) (o : out16 a b z)
      (u : ins m 0 c d a y≤m a z+k) (v : ins m 0 c d b y≤m b z+k) :
      min (x-a+ins m 0 c d a y) (b-x+ins m 0 c d b y) ≤ m x z+k := by
    rcases min_le_iff.mp (h x z l r o) with g|g
    · apply min_le_of_left_le;linarith only [g,u]
    · apply min_le_of_right_le;linarith only [g,v]
  rw [show ins m 0 c d x y=min (m x y) (min (m x c+0+m d y) (m x d+0+m c y)) from rfl]
  simp only [add_zero]
  refine le_min ?_ (le_min ?_ ?_)
  · simpa only [add_zero] using chain y 0 t (by rw [add_zero];apply keep) (by rw [add_zero];apply keep)
  · exact chain c (m d y) i (by simpa using via m 0 c d a y) (by simpa using via m 0 c d b y)
  · exact chain d (m c y) j (by simpa using back m 0 c d a y) (by simpa using back m 0 c d b y)

def Blank16 {ι : Type} (u : ι → Edge) (s : List ι) (a b : ℝ) :=
  ∀ i ∈ s, out16 a b (u i).1 ∧ out16 a b (u i).2

theorem vacant16 {ι : Type} {u : ι → Edge} {s : List ι}
    (h : Blank16 u s a b) : Empty16 (metric u 0 s) a b := by
  induction s with
  | nil => exact clear16 a b
  | cons i s ih =>
    obtain ⟨l,r⟩:=h i (by simp)
    exact (ih fun j hj=>h j (List.mem_cons_of_mem _ hj)).add l r

theorem Blank16.sub {ι : Type} {u : ι → Edge} {s : List ι}
    (h : Blank16 u s a b) (i : a≤c) (j : d≤b) : Blank16 u s c d := by
  have g (x : ℝ) (w : out16 a b x) : out16 c d x :=
    w.imp (fun z=>z.trans i) (fun z=>j.trans z)
  exact fun k l=>⟨g _ (h k l).1,g _ (h k l).2⟩
#print axioms vacant16
end
end LimitPath
