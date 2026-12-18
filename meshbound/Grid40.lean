import CouplingMain
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
namespace Grid40
open Many38 Shortcuts
variable {n k : ℕ} {v : Plan n k}
def bare (n : ℕ) := square n base
def bill (v : Plan n k) (l : List (Fin k)) := square n (metric (draw v) (1/n) l)
def ok (e : Chord n) := e.1.val+1<e.2.val
def one (e : Chord n) := bill (fun _ : Fin 1=>e) [0]
def bestEdge (e : Chord n) := ok e ∧ ∀ f : Chord n, ok f → one e≤one f

theorem no_edge (h : 0<n) : 1/3-1/(n:ℝ)≤bare n := by
  have z : Regular base:=regular (fun _ : Fin 1=>anchor) [] (le_refl (0:ℝ))
  unfold bare
  linarith only [straight_area,(quadrature h z).1]

theorem from_grid (h : 0<n) (v : Plan n k) (l : List (Fin k)) :
    state (draw v) l≤bill v l+1/(n:ℝ) := by
  have a : (0:ℝ)≤1/n := by positivity
  refine le_trans ?_ (quadrature h (regular (draw v) l a)).1
  have t : ∀ x y, metric (draw v) 0 l x y≤metric (draw v) (1/n) l x y+0 := by
    intro x y
    rw [add_zero]
    exact maximal (draw v) l (good _ _ le_rfl) (direct _ _ _)
      (fun i hi=>(uses _ le_rfl l i hi).trans a) x y
  simpa only [add_zero,state] using area_le (regular _ _ le_rfl) (regular _ _ a) t

theorem to_grid (h : 0<n) (v : Plan n k) (l : List (Fin k)) :
    bill v l ≤ state (draw v) l+1/(n:ℝ)+l.length*(1/(n:ℝ)) := by
  have a : (0:ℝ)≤1/n := by positivity
  have t := defect (draw v) l le_rfl a (good (draw v) l a) (direct _ _ _)
      (fun i hi=>by rw [zero_add];exact uses _ a l i hi)
  have m := area_le (regular _ _ a) (regular _ _ le_rfl) t
  unfold state bill
  linarith only [m,(quadrature h (regular (draw v) l a)).2]

theorem mesh (h : 1000≤n) : 1/(n:ℝ)≤1/1000 := by
  have hn : (1000:ℝ)≤n:=by exact_mod_cast h
  exact one_div_le_one_div_of_le (by norm_num) hn

theorem witness (h : 1000≤n) : ∃ e : Chord n, ok e ∧ one e≤206/1000 := by
  let u : Layout 1:=fun _=>anchor
  have vu : u∈box 1:=mem_of_valid fun _=>anchor_valid
  obtain ⟨v,g,d⟩:=distinct_grid vu (r:=1) (by decide) (by omega : 2*1+1≤n)
  refine ⟨v 0,g.2 0,?_⟩
  have z (i : Fin 1) : i=0:=by omega
  have e : one (v 0)=bill v [0] := by
    unfold one
    rw [show (fun _ : Fin 1=>v 0)=v by funext i;rw [z i]]
  rw [e]
  have a:=to_grid (by omega : 0<n) v [0]
  have b:=state_move (draw v) u [0]
  change state (draw v) [0]≤single anchor+([0] : List (Fin 1)).length*(2*dist (draw v) u) at b
  simp only [List.length_cons,List.length_nil,Nat.cast_zero,Nat.cast_one,Nat.cast_add] at a b d
  have j : (2*(1:ℝ)+2)/n=4*(1/(n:ℝ)):=by ring
  linarith only [a,b,d,j,mesh h,Budget35.anchor_cap]

theorem exists_best (h : 1000≤n) : ∃ e : Chord n, bestEdge e ∧ one e≤206/1000 := by
  classical
  obtain ⟨f,a,b⟩:=witness h
  let S := Finset.univ.filter (fun e : Chord n=>ok e)
  have m (e : Chord n) : e∈S ↔ ok e :=by simp [S]
  obtain ⟨e,t,g⟩:=Finset.exists_min_image S one ⟨f,(m f).mpr a⟩
  exact ⟨e,⟨(m e).mp t,fun j hj=>g j ((m j).mpr hj)⟩,(g f ((m f).mpr a)).trans b⟩

theorem point {e : Chord n} (h : 1000≤n) (hv : Legal v) (he : bestEdge e)
    (small : one e≤206/1000) (l : List (Fin k)) :
    bare n-1/50+l.length*(one e-bare n+1/50)+emptyFlag l*(1/50)≤bill v l := by
  have hn : 0<n:=by omega
  have a : 332/1000≤bare n:=by linarith only [no_edge hn,mesh h]
  match l with
  | [] =>
    rw [show bill v []=bare n from rfl]
    simp [emptyFlag]
  | [i] =>
    have j : one e≤bill v [i]:=he.2 (v i) (hv.2 i)
    simp only [List.length_cons,List.length_nil,Nat.cast_zero,Nat.cast_one,Nat.cast_add,emptyFlag]
    linarith only [j]
  | [i,j] =>
    have b : low17≤state (draw v) [i,j]:=pair17 (valid_of_mem (drawn hv) j) (valid_of_mem (drawn hv) i)
    simp only [List.length_cons,List.length_nil,Nat.cast_zero,Nat.cast_one,Nat.cast_add,emptyFlag]
    linarith only [b,from_grid hn v [i,j],mesh h,low_num17,a,small]
  | i::j::r::l =>
    have z : one e-bare n+1/50≤0:=by linarith only [small,a]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,emptyFlag]
    linarith only [small,a,mesh h,from_grid hn v (i::j::r::l),Many38.pos (draw v) (i::j::r::l),
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) l.length) z]

#print axioms from_grid
#print axioms to_grid
#print axioms witness
#print axioms exists_best
#print axioms point
end Grid40
end
end LimitPath
