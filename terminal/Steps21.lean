import Layers21
import Tight21
set_option autoImplicit false
set_option maxHeartbeats 6000000
noncomputable section
namespace Reentry.Terminal
open Path Shortcuts
variable {n k : ℕ} {v w : Profile} {x y z : ℝ}

def unitMove (e f : Chord n) :=
  (e.1=f.1 ∧ e.2.val≤f.2.val+1 ∧ f.2.val≤e.2.val+1) ∨
  (e.2=f.2 ∧ e.1.val≤f.1.val+1 ∧ f.1.val≤e.1.val+1)

def Neighbors (v w : Profile) (n : ℕ) :=
  ∃ a b e f : Chord n, legal a b e ∧ legal a b f ∧ unitMove e f ∧
    triple a b e=v ∧ triple a b f=w

theorem moved_pair {e f : Chord n} (m : unitMove e f) (i j : ℕ) :
    saveAt e i j ≤ saveAt f i j + if 0<saveAt e i j then 1 else 0 := by
  have near (a b : Fin n) (p : a.val≤b.val+1) (q : b.val≤a.val+1) :
      dist ([] : Net n) i b.val ≤ dist ([] : Net n) i a.val +1 ∧
      dist ([] : Net n) b.val j ≤ dist ([] : Net n) a.val j +1 := by
    simp only [dist]
    omega
  have first {a b:ℕ} (c:ℕ) (k:b≤a+1) : b+1+c≤a+1+c+1 := by omega
  have compare (a b c d r : ℕ) (p : c≤a+1) (q : d≤b+1) :
      min r (min c d)≤min r (min a b)+1 := by omega
  have h:dist [f] i j≤dist [e] i j + 1 := by
    rw [dist,dist]
    apply compare
    · rcases m with ⟨l,d,q⟩|⟨l,d,q⟩
      · rw [l]
        exact Nat.add_le_add_left (near _ _ d q).2 _
      · rw [l]
        exact first _ (near _ _ d q).1
    · rcases m with ⟨l,d,q⟩|⟨l,d,q⟩
      · rw [l]
        exact first _ (near _ _ d q).1
      · rw [l]
        exact Nat.add_le_add_left (near _ _ d q).2 _
  unfold saveAt
  split <;> omega

theorem moved_save {e f : Chord n} (m : unitMove e f) :
    saving [e] ≤ saving [f]+layer e 0 := by
  change agg n (fun j=>agg j (fun i=>saveAt e i j))≤
    agg n (fun j=>agg j (fun i=>saveAt f i j))+layer e 0
  unfold layer
  rw [← agg_plus]
  apply agg_le
  intro j _
  rw [← agg_plus]
  exact agg_le fun i _=>moved_pair m i j

theorem move_bound (h : Neighbors v w n) :
    4*A v w ≤ ((↑(n-1):ℤ))^2 := by
  obtain ⟨a,b,e,f,⟨_,_,l,_⟩,_,m,rfl,rfl⟩:=h
  have d : 4*saving [e]≤4*saving [f]+(n-1)^2 := by
    have q:=one_layer e l 0
    rw [Nat.sub_zero] at q
    linarith only [q,moved_save m]
  have g : 4*(saving [e]:ℤ)≤4*(saving [f]:ℤ)+((↑(n-1):ℤ))^2:=by exact_mod_cast d
  simp only [A,triple, Nat.cast_add]
  linarith only [g]

theorem move_ceiling (h : Neighbors v w n) (hn : 4≤n) (r : Return v w x y z) :
    x+1≤(↑(n/2):ℝ) := by
  let k:=n/2-1
  have l : (↑(n/2):ℝ)=(k:ℝ)+1 := by
    exact_mod_cast (show n/2=k+1 by unfold k;omega)
  by_contra! bad
  have a : (k:ℝ)<x:=by linarith
  have c: (↑(n-1):ℤ)≤2*(k:ℤ)+2 := by unfold k;omega
  have t : 2≤(k:ℤ)+1:=by unfold k;omega
  have d:=pow_le_pow_left₀ (Int.natCast_nonneg (n-1)) c 2
  linarith only [(cost_floor r a.le).2 a,move_bound h,d,t]

theorem real_floor (r : Return v w x y z) : x^2 < (A v w:ℝ) := by
  obtain ⟨c,g⟩:=convex_gap r
  obtain ⟨a,_,b⟩:=g x le_rfl
  unfold gap at a
  have m : (1:ℝ)≤C v w:=by exact_mod_cast c
  linarith only [a,mul_pos r.1 b,mul_le_mul_of_nonneg_right m (sq_nonneg x)]

theorem terminal_bound (h : feasible n v) (r : Return v w x y z) :
    8*x^2 < (n:ℝ)*↑(n-1)*↑(2*n-1) := by
  have m : 8*(v.s:ℝ) ≤ (n:ℝ)*↑(n-1)*↑(2*n-1) := by exact_mod_cast path_single h
  have j:=real_floor r
  simp only [A,Int.cast_sub,Int.cast_natCast] at j
  linarith only [m,j,Nat.cast_nonneg (α:=ℝ) w.s]

theorem discrete_bound (h : feasible n v) (r : Return v w x y z)
   (a : (k:ℝ)<x) : 8*(k^2+3*k+1) ≤ n*(n-1)*(2*n-1) := by
  have q := (cost_floor r a.le).2 a
  unfold A at q
  have t : k^2+3*k+1≤v.s := by
    exact_mod_cast (show (k:ℤ)^2+3*k+1≤v.s by omega)
  exact (Nat.mul_le_mul_left 8 t).trans (path_single h)

theorem between {P:Profile → Prop} (i : 0<x) (j : x<y) (l : y<z)
    (a : Win P v x) (b : Win P v z) (t : ¬Win P v y) :
    ∃ w, P w ∧ Return v w x y z := by
  have q : ¬∀ w, P w → score w y≤score v y := fun g=>t ⟨a.1,g⟩
  push_neg at q
  obtain ⟨w,f,e⟩:=q
  exact ⟨w,f,i,j,l,a.2 w f,e,b.2 w f⟩

theorem no_gap (i : 0<x) (j : x<y) (l : y<z)
    (a : Win (feasible n) v x) (b : Win (feasible n) v z)
    (cap : (n:ℝ)*↑(n-1)*↑(2*n-1)≤8*x^2) :
    Win (feasible n) v y := by
  by_contra t
  obtain ⟨w,_,f⟩:=between i j l a b t
  exact (not_lt.mpr cap) (terminal_bound a.1 f)

#print axioms move_bound
#print axioms move_ceiling
#print axioms terminal_bound
#print axioms discrete_bound
#print axioms no_gap
end Reentry.Terminal
