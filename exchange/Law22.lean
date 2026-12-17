import Margin22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

/-- Conditional law of the active background edges given that the tested slot opens. -/
abbrev Cases (n : ℕ) := List (ℝ × Net n)
def avg (w : Cases n) (f : Net n→ℝ) : ℝ :=
  match w with
  | [] => 0
  | (p,es)::ws => p*f es + avg ws f

def supported (es : Net n) (w : Cases n) : Prop :=
  ∀ z∈w, 0≤z.1 ∧ ∀ e∈z.2, e∈es
structure Law (es : Net n) (w : Cases n) : Prop where
  support : supported es w
  norm : avg w (fun _=>1)=1

def benefit (e : Chord n) (fs : Net n) : ℝ := marginal e fs
def excess (e : Chord n) (fs : Net n) : ℝ := ↑(residual e fs-1)
def reply (es : Net n) (w : Cases n) (e : Chord n) : Prop :=
  admissible e ∧ e∉es ∧
  ∀ f : Chord n, admissible f → f∉es → avg w (benefit f)≤avg w (benefit e)

variable {es : Net n} {w : Cases n} {e : Chord n} {s m : ℕ}

theorem avg_mono (h : supported es w) {f g : Net n→ℝ}
    (cmp : ∀ fs : Net n, (∀ j∈fs, j∈es) → f fs≤g fs) : avg w f ≤ avg w g := by
  induction w with
  | nil => exact le_rfl
  | cons x ws ih=>
    obtain ⟨p,t⟩:=x
    obtain ⟨l,d⟩:=h (p,t) (by simp)
    exact add_le_add (mul_le_mul_of_nonneg_left (cmp t d) l)
      (ih fun z u=>h z (List.mem_cons_of_mem _ u))

theorem avg_scale (w : Cases n) (a : ℝ) (f : Net n→ℝ) :
    avg w (fun fs=>a*f fs)=a*avg w f := by
  induction w with
  | nil=>simp [avg]
  | cons z ws ih=>obtain ⟨p,t⟩:=z;rw [avg,avg,ih];ring

theorem avg_const (h : Law es w) (a : ℝ) : avg w (fun _=>a)=a := by
  simpa only [mul_one,h.norm] using avg_scale w a (fun _=>1)

theorem room_gain (h : Law es w) (enough : es.length<m) (room : m*s<n) (hs:2≤s) :
    ∃ f : Chord n, admissible f ∧ f∉es ∧ span f=s ∧ (cone s:ℝ)≤avg w (benefit f) := by
  obtain ⟨f,b,k,x,t⟩:=guaranteed es enough room hs
  refine ⟨f,b,k,x,?_⟩
  exact (avg_const h (cone s)).ge.trans
    (avg_mono h.support (fun fs sub=>by unfold benefit;exact_mod_cast t fs sub))

theorem reply_floor (h : Law es w) (r : reply es w e)
    (enough : es.length<m) (room : m*s<n) (hs:2≤s) :
    (cone s:ℝ)≤avg w (benefit e) ∧
    4*(cone s:ℝ)≤(n:ℝ)^2*avg w (excess e) ∧ 4*cone s≤n^2*(span e-1) := by
  obtain ⟨f,b,k,_,t⟩:=room_gain h enough room hs
  have a:=t.trans (r.2.2 f b k)
  have l : avg w (fun fs=>4*benefit e fs) ≤ avg w (fun fs=>(n:ℝ)^2*excess e fs) := by
    apply avg_mono h.support
    intro fs _
    unfold benefit excess
    exact_mod_cast upper e fs
  rw [avg_scale,avg_scale] at l
  have y:4*(cone s:ℝ)≤(n:ℝ)^2*avg w (excess e) := by linarith only [l,a]
  refine ⟨a,y,?_⟩
  have v : avg w (excess e) ≤ avg w (fun _=> (↑(span e-1):ℝ)) := by
    apply avg_mono h.support
    intro fs _
    unfold excess
    exact_mod_cast Nat.sub_le_sub_right (span_bound r.1 fs) 1
  rw [avg_const h] at v
  exact_mod_cast y.trans (mul_le_mul_of_nonneg_left v (sq_nonneg _))

/-- A quantitative loss certificate for a single-slot replacement. -/
theorem improve (h : Law es w) (e : Chord n)
    (enough : es.length<m) (room : m*s<n) (hs:2≤s) :
    ∃ f : Chord n, admissible f ∧ f∉es ∧ span f=s ∧
      4*(cone s:ℝ) - (n:ℝ)^2*avg w (excess e) ≤
        4*(avg w (benefit f)-avg w (benefit e)) := by
  obtain ⟨f,b,k,l,t⟩:=room_gain h enough room hs
  refine ⟨f,b,k,l,?_⟩
  have y : avg w (fun fs=>4*benefit e fs) ≤ avg w (fun fs=>(n:ℝ)^2*excess e fs) := by
    apply avg_mono h.support
    intro fs _
    unfold benefit excess
    exact_mod_cast upper e fs
  rw [avg_scale,avg_scale] at y
  linarith only [t,y]

#print axioms room_gain
#print axioms reply_floor
#print axioms improve
end Reentry.Exchange
