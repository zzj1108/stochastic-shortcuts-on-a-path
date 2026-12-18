import FiniteBudgetMain
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
namespace Mesh41
open Many38 Grid40 Shortcuts
variable {n k : ℕ} {v : Plan n k}

theorem round_down (h : 100≤n) {x : ℝ} (a : 0≤x) (b : x<1) :
    ∃ i : Fin n, x-1/100≤pt n i.val ∧ pt n i.val≤x := by
  have g : (100:ℝ)≤n:=by exact_mod_cast h
  have N : (0:ℝ)<n:=by linarith
  have p : (low n x:ℝ)≤n*x:=Nat.floor_le (by positivity)
  have q : (n:ℝ)*x<low n x+1:=Nat.lt_floor_add_one _
  have m : (low n x:ℝ)<n:=p.trans_lt (by simpa using mul_lt_mul_of_pos_left b N)
  have f : low n x<n:=by exact_mod_cast m
  refine ⟨⟨_,f⟩,(le_div_iff₀ N).mpr ?_,(div_le_iff₀ N).mpr ?_⟩ <;>
    dsimp <;> linarith only [p,q,g]

theorem near {a b : ℝ} (v : valid (a,b)) (u : (1-τ)/2-1/100≤a) (w : a≤(1-τ)/2)
    (x : (1+τ)/2-1/100≤b) (y : b≤(1+τ)/2) : single (a,b)≤197/1000 := by
  have t:=tau_bounds
  have d : (b-a-τ)^2≤(1/100:ℝ)^2:=by
    nlinarith only [mul_nonneg (show 0≤1/100-(b-a-τ) by linarith) (show 0≤1/100+(b-a-τ) by linarith)]
  have f : (a+b-1)^2≤(2/100:ℝ)^2:=by
    nlinarith only [mul_nonneg (show 0≤2/100-(a+b-1) by linarith) (show 0≤2/100+(a+b-1) by linarith)]
  linarith only [d,f,gap_formula v,Budget35.anchor_cap,
    mul_nonneg (sq_nonneg (b-a-τ)) (show 0≤b-a+2*τ by linarith),
    mul_nonneg (sq_nonneg (a+b-1)) (show 0≤1-(b-a) by linarith)]

theorem unit (h : 100≤n) : 1/(n:ℝ)≤1/100 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)

theorem best (h : 100≤n) : ∃ e : Chord n, bestEdge e ∧ one e≤217/1000 := by
  classical
  have t:=tau_bounds
  obtain ⟨i,a,b⟩:=round_down h (x:=(1-τ)/2) (by linarith) (by linarith)
  obtain ⟨j,c,d⟩:=round_down h (x:=(1+τ)/2) (by linarith) (by linarith)
  have g : pt n i.val+1/(n:ℝ)<pt n j.val:=by linarith [unit h]
  unfold pt at g
  rw [←add_div,div_lt_div_iff_of_pos_right (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega))] at g
  have o : i.val+1<j.val:=by exact_mod_cast g
  let v : Plan n 1:=fun _=>(i,j)
  have l : Legal v:=⟨fun _ _ _=>Subsingleton.elim _ _,fun _=>o⟩
  have z : state (draw v) [0]≤197/1000:=
    near (a:=pt n i.val) (b:=pt n j.val) (valid_of_mem (drawn l) 0) a b c d
  have q:=to_grid (by omega : 0<n) v [0]
  simp only [List.length_cons,List.length_nil,Nat.cast_zero,Nat.cast_one,Nat.cast_add] at q
  have w : Grid40.one (i,j)≤217/1000:=by
    change Grid40.bill v [0]≤_
    linarith only [z,q,unit h]
  let S:=Finset.univ.filter (fun e : Chord n=>ok e)
  have m (e : Chord n) : e∈S ↔ ok e:=by simp [S]
  obtain ⟨e,r,f⟩:=Finset.exists_min_image S Grid40.one ⟨(i,j),(m (i,j)).mpr o⟩
  exact ⟨e,⟨(m e).mp r,fun j hj=>f j ((m j).mpr hj)⟩,(f _ ((m (i,j)).mpr o)).trans w⟩

theorem triple {u : Layout k} (h : u∈box k) (i j r : Fin k) :
    7674/10^5≤state u [i,j,r] := by
  let g : Fin 3 → Fin k:=fun x=>if x=0 then i else if x=1 then j else r
  have a : u ∘ g∈box 3:=mem_of_valid (fun x=>valid_of_mem h (g x))
  have t:=all_open17 a
  simp only [U,score,metric,Function.comp_apply,show g 0=i from rfl,show g 1=j from rfl,show g 2=r from rfl] at t
  simpa only [state,metric] using t
theorem point {e : Chord n} (h : 100≤n) (hv : Legal v) (he : bestEdge e)
    (small : Grid40.one e≤217/1000) (l : List (Fin k)) :
    bare n-1/50+l.length*(Grid40.one e-bare n+1/50)+emptyFlag l*(1/50)≤Grid40.bill v l := by
  have hn : 0<n:=by omega
  have a : 323/1000≤bare n:=by linarith only [no_edge hn,unit h]
  match l with
  | [] =>
    rw [show Grid40.bill v []=bare n from rfl]
    simp [emptyFlag]
  | [i] =>
    have j : Grid40.one e≤Grid40.bill v [i]:=he.2 (v i) (hv.2 i)
    simp only [List.length_cons,List.length_nil,Nat.cast_zero,Nat.cast_one,Nat.cast_add,emptyFlag]
    linarith only [j]
  | [i,j] =>
    have b : low17≤state (draw v) [i,j]:=pair17 (valid_of_mem (drawn hv) j) (valid_of_mem (drawn hv) i)
    simp only [List.length_cons,List.length_nil,Nat.cast_zero,Nat.cast_one,Nat.cast_add,emptyFlag]
    linarith only [b,from_grid hn v [i,j],unit h,low_num17,a,small]
  | [i,j,r] =>
    simp only [List.length_cons,List.length_nil,Nat.cast_zero,Nat.cast_one,Nat.cast_add,emptyFlag]
    linarith only [triple (drawn hv) i j r,from_grid hn v [i,j,r],unit h,a,small]
  | i::j::r::b::l =>
    have z : Grid40.one e-bare n+1/50≤0:=by linarith only [small,a]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,emptyFlag]
    linarith only [small,a,unit h,from_grid hn v (i::j::r::b::l),Many38.pos (draw v) (i::j::r::b::l),
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) l.length) z]

variable {p : Fin k → ℝ}
theorem bound (hn : 100≤n) (hv : Legal v) {e : Chord n} (he : bestEdge e)
    (small : Grid40.one e≤217/1000) (h : ∀ i,Prob (p i)) (s : loadP p (List.finRange k)≤1) :
    target e (loadP p (List.finRange k))+pairP p (List.finRange k)/75≤costP v p := by
  unfold costP target
  linarith only [penalized h s (by norm_num : (0:ℝ)≤1/50) (point hn hv he small)]

theorem equality (hn : 100≤n) (hv : Legal v) {e : Chord n} (he : bestEdge e)
    (small : Grid40.one e≤217/1000) (h : ∀ i,Prob (p i)) (s : loadP p (List.finRange k)≤1) :
    costP v p=target e (loadP p (List.finRange k)) ↔
    pairP p (List.finRange k)=0 ∧ ∀ i,0<p i → bestEdge (v i) := by
  constructor
  · intro eq
    have z : pairP p (List.finRange k)=0:=by
      linarith only [eq,bound hn hv he small h s,(Many38.signs h (List.finRange k)).2.1]
    refine ⟨z,?_⟩
    intro i hi
    have a (j : Fin k) (g : 0<p j) : Grid40.bill v [j]=Grid40.one (v i):=by
      rw [unique_rate h z (by simp) (by simp) g hi];rfl
    have l : loadP p (List.finRange k)≠0:=fun c=>hi.ne' (zero_of_sum h c (by simp))
    rw [costP,sparse h z a,show Grid40.bill v []=bare n from rfl,target] at eq
    have b:=mul_left_cancel₀ l (add_left_cancel eq)
    exact ⟨hv.2 i,fun f hf=>b.trans_le (he.2 f hf)⟩
  · rintro ⟨z,g⟩
    have a (i : Fin k) (t : 0<p i) : Grid40.bill v [i]=Grid40.one e:=
      le_antisymm ((g i t).2 e he.1) (he.2 _ (hv.2 i))
    rw [costP,sparse h z a]
    rfl

theorem finite_budget (hn : 100≤n) (hv : Legal v) (i : Fin k) {s : ℝ} (hs : Prob s) :
    ∃ e : Chord n, bestEdge e ∧
      ((∀ j,Prob (focusP i s j)) ∧ loadP (focusP i s) (List.finRange k)=s ∧
        ∃ u : Plan n k, Legal u ∧ u i=e ∧ costP u (focusP i s)=target e s) ∧
      ∀ w : Plan n k, Legal w → ∀ q : Fin k → ℝ, (∀ j,Prob (q j)) →
        loadP q (List.finRange k)=s →
        target e s+pairP q (List.finRange k)/75≤costP w q ∧
        (costP w q=target e s ↔ pairP q (List.finRange k)=0 ∧ ∀ j,0<q j → bestEdge (w j)) := by
  obtain ⟨e,g,c⟩:=best hn
  refine ⟨e,g,attained hv g i hs,?_⟩
  intro w hw q f a
  subst s
  exact ⟨bound hn hw g c f hs.2,equality hn hw g c f hs.2⟩

#print axioms best
#print axioms triple
#print axioms point
#print axioms finite_budget
end Mesh41
end
end LimitPath
