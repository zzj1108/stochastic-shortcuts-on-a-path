import Energy
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
variable {ι : Type} {w p : ℝ} {f : D} {k n : ℕ}

def total (e : ι→ℝ) (s : List ι) := (s.map e).sum

theorem fine_repair (u : ι → Edge) (s : List ι) (h : 0≤w) (e : ι→ℝ) (r : ∀ i, 0≤e i)
    (m : Pseudo f) (g : ∀ i∈s, f (u i).1 (u i).2≤w+e i) :
    ∃ d : D, Pseudo d ∧ (∀ x y,d x y≤f x y) ∧
      (∀ i∈s,d (u i).1 (u i).2≤w) ∧ ∀ x y, f x y≤d x y+total e s := by
  induction s with
  | nil => exact ⟨f,m,fun _ _=>le_rfl,by simp,by simp [total]⟩
  | cons i s ih =>
    obtain ⟨d,t,l,q,z⟩ := ih (fun j hj=>g j (List.mem_cons_of_mem _ hj))
    let a := (u i).1
    let b := (u i).2
    refine ⟨ins d w a b,inserted t h a b,fun x y=>(keep _ _ _ _ _ _).trans (l x y),?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with eq|u'
      · subst j;exact toll t _ _ _
      · exact (keep _ _ _ _ _ _).trans (q j u')
    · intro x y
      have v : d a b≤w+e i := (l a b).trans (g i (List.mem_cons_self ..))
      rw [show total e (i::s)=e i+total e s by simp [total]]
      linarith only [z x y,penalty t (r i) v x y]

theorem fine_mean (hp : Prob p) (s : List ι) (e : ι→ℝ)
    {f g : List ι → ℝ} {a : ℝ} (h : ∀ l, f l ≤ g l + a + total e l) :
    mean p s f ≤ mean p s g + a + p*total e s := by
  induction s generalizing a f g with
  | nil => simpa [mean,total] using h []
  | cons i s ih =>
    have t (l : List ι) : total e (i::l)=e i+total e l := by simp [total]
    have z := ih h
    have r : mean p s (fun l=>f (i::l)) ≤ mean p s (fun l=>g (i::l)) + (a+e i) + p*total e s := by
      apply ih
      intro l
      have q := h (i::l)
      rw [t] at q
      linarith
    rw [mean,mean,t]
    linarith only [mul_le_mul_of_nonneg_left z (sub_nonneg.mpr hp.2),mul_le_mul_of_nonneg_left r hp.1]

def shift (u v : Layout k) (i : Fin k) : ℝ := |(v i).1-(u i).1|+|(u i).2-(v i).2|
def motion (u v : Layout k) := total (shift u v) (List.finRange k)

theorem state_shift (u v : Layout k) (s : List (Fin k)) (h : 0≤w) (x y : ℝ) :
    metric u w s x y≤metric v w s x y+total (shift u v) s := by
  have t := good u s h
  have q (i : Fin k) (hi : i∈s) :
      metric u w s (v i).1 (v i).2≤w+shift u v i := by
    unfold shift
    linarith only [t.tri (v i).1 (u i).1 (v i).2,t.tri (u i).1 (u i).2 (v i).2,
      uses u h s i hi,direct u w s (v i).1 (u i).1,direct u w s (u i).2 (v i).2]
  obtain ⟨d,m,l,g,z⟩ := fine_repair v s h (shift u v) (by intro i;unfold shift;positivity) t q
  have a := maximal v s m (fun i j=>(l i j).trans (direct u w s i j)) g x y
  exact (z x y).trans (add_le_add_right a _)

theorem finite_move (v z : Plan n k) (hn : 0<n) (hp : Prob p) :
    value v p ≤ value z p + p*motion (draw v) (draw z) := by
  let f := fun (t : Plan n k) s=>square n (metric (draw t) (1/n) s)
  have u (s : List (Fin k)) : f v s ≤ f z s+0+total (shift (draw v) (draw z)) s := by
    rw [add_zero]
    exact avg_le hn (fun x=>avg_le hn (state_shift _ _ s (by positivity) x))
  simpa only [add_zero] using fine_mean hp (List.finRange k) _ u

theorem finite_motion (v z : Plan n k) (hn : 0<n) (hp : Prob p) :
    |value v p - value z p| ≤ p*motion (draw v) (draw z) := by
  have h : shift (draw v) (draw z)=shift (draw z) (draw v) := by
    funext i
    unfold shift
    rw [abs_sub_comm ((draw z i).1),abs_sub_comm ((draw v i).2)]
  have t := finite_move z v hn hp
  unfold motion at *
  rw [← h] at t
  have a := finite_move v z hn hp
  unfold motion at a
  rw [abs_le]
  constructor <;> linarith

theorem continuum_motion (u v : Layout k) (hp : Prob p) :
    energy u p ≤ energy v p + p*motion u v := by
  let f := fun (t : Layout k) s=>area (metric t 0 s)
  have a (s : List (Fin k)) : f u s ≤ f v s+0+total (shift u v) s := by
    rw [add_zero]
    exact area_le (regular _ _ le_rfl) (regular _ _ le_rfl) (state_shift u v s le_rfl)
  simpa only [add_zero] using fine_mean hp (List.finRange k) _ a

theorem one_step (v z : Plan n k) (hn : 0<n) (hp : Prob p)
    (h : motion (draw v) (draw z) ≤ 1/(n:ℝ)) :
    |value v p - value z p| ≤ p/n := by
  have t := (finite_motion v z hn hp).trans (mul_le_mul_of_nonneg_left h hp.1)
  simpa using t
#print axioms finite_motion
#print axioms continuum_motion
#print axioms one_step
end
end LimitPath
