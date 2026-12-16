import BraidMain
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d r : ℝ} {m : D}

variable {n : ℕ}
def gridBraid (a b c d : Fin n) : Plan n 3 :=
  fun i=>if i=0 then (a,c) else if i=1 then (a,d) else (b,d)

theorem gridBraid_legal {i j k l : Fin n} (ab : i.val+1<j.val) (bc : j.val+1<k.val)
    (cd : k.val+1<l.val) : Legal (gridBraid i j k l) := by
  have ij : i≠j:=by intro h;subst j;omega
  have kl : k≠l:=by intro h;subst l;omega
  have f (s : Fin 3) : s=0 ∨ s=1 ∨ s=2:=by omega
  constructor
  · intro s t h
    rcases f s with rfl|rfl|rfl <;> rcases f t with rfl|rfl|rfl <;>
      simp [gridBraid,ij,kl,Ne.symm ij,Ne.symm kl] at h ⊢
  · intro s
    rcases f s with rfl|rfl|rfl <;> simp [gridBraid] <;> omega

theorem gridBraid_draw (i j k l : Fin n) :
    draw (gridBraid i j k l)=braid (pt n i.val) (pt n j.val) (pt n k.val) (pt n l.val) := by
  funext s
  have f : s=0 ∨ s=1 ∨ s=2:=by omega
  rcases f with rfl|rfl|rfl <;> rfl

theorem braid_move {u v w z : ℝ} (hr : 0≤r) (h1 : |a-u|≤r) (h2 : |b-v|≤r)
    (h3 : |c-w|≤r) (h4 : |d-z|≤r) :
    dist (braid a b c d) (braid u v w z)≤r := by
  apply (dist_pi_le_iff hr).mpr
  intro i
  have f : i=0 ∨ i=1 ∨ i=2:=by omega
  rcases f with rfl|rfl|rfl <;> rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
  · exact ⟨h1,h3⟩
  · exact ⟨h1,h4⟩
  · exact ⟨h2,h4⟩

theorem near_site (hn : 100≤n) (lo : 0≤a) (hi : a≤9/10) :
    ∃ i : Fin n, |pt n i.val-a|≤(1/2:ℝ)/n := by
  have h : (100:ℝ)≤n:=by exact_mod_cast hn
  have z : (0:ℝ)<n:=by linarith
  let i:=⌊(n:ℝ)*a+1/2⌋₊
  have l : (i:ℝ)≤(n:ℝ)*a+1/2:=Nat.floor_le (by positivity)
  have g : (n:ℝ)*a+1/2<(i:ℝ)+1:=Nat.lt_floor_add_one _
  have x : (i:ℝ)<n:=by linarith [mul_le_mul_of_nonneg_left hi z.le]
  refine ⟨⟨i,by exact_mod_cast x⟩,?_⟩
  change |(i:ℝ)/n-a|≤_
  rw [div_sub' z.ne',abs_div,abs_of_pos z,div_le_div_iff_of_pos_right z,abs_le]
  constructor <;> linarith

theorem spaced_grid (hn : 100≤n) {i j : Fin n} (g : 1/20≤b-a)
    (l : |pt n i.val-a|≤(1/2:ℝ)/n) (r : |pt n j.val-b|≤(1/2:ℝ)/n) :
    i.val+1<j.val := by
  have h : (100:ℝ)≤n:=by exact_mod_cast hn
  have z : (0:ℝ)<n:=by linarith
  rw [pt,div_sub' z.ne',abs_div,abs_of_pos z,div_le_div_iff_of_pos_right z,abs_le] at l r
  have e : (i.val:ℝ)+1<j.val:=by linarith [mul_le_mul_of_nonneg_left g z.le]
  exact_mod_cast e

theorem rounded15 (hn : 100≤n) (ha : 0≤a) (hd : d≤9/10)
    (ab : 1/20≤b-a) (bc : 1/20≤c-b) (cd : 1/20≤d-c) :
    ∃ v : Plan n 3,Legal v ∧ dist (draw v) (braid a b c d)≤(1/2:ℝ)/n := by
  obtain ⟨i,l⟩:=near_site hn ha (by linarith)
  obtain ⟨j,g⟩:=near_site hn (a:=b) (by linarith) (by linarith)
  obtain ⟨k,h⟩:=near_site hn (a:=c) (by linarith) (by linarith)
  obtain ⟨m,t⟩:=near_site hn (by linarith) hd
  refine ⟨gridBraid i j k m,gridBraid_legal (spaced_grid hn ab l g)
    (spaced_grid hn bc g h) (spaced_grid hn cd h t),?_⟩
  rw [gridBraid_draw]
  exact braid_move (by positivity) l g h t
#print axioms rounded15
end
end LimitPath
