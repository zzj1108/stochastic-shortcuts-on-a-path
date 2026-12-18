import Grid40
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
namespace Grid40
open Many38 Shortcuts
variable {n k : ℕ} {v : Plan n k} {p : Fin k → ℝ}
def focusP (i : Fin k) (s : ℝ) := fun j=>if j=i then s else 0
def costP (v : Plan n k) (p : Fin k → ℝ) := avgP p (List.finRange k) (bill v)
def target (e : Chord n) (s : ℝ) := (1-s)*bare n+s*one e

theorem place (hv : Legal v) {e : Chord n} (he : ok e) (i : Fin k) :
    ∃ u : Plan n k, Legal u ∧ u i=e := by
  by_cases b : ∃ j, v j=e
  · obtain ⟨j,rfl⟩:=b
    let σ : Equiv.Perm (Fin k):=Equiv.swap i j
    exact ⟨v ∘ σ,⟨hv.1.comp σ.injective,fun j=>hv.2 (σ j)⟩,by simp [σ]⟩
  · let u : Plan n k:=fun j=>if j=i then e else v j
    have m (j : Fin k) : v j≠e:=fun h=>b ⟨j,h⟩
    refine ⟨u,⟨?_,?_⟩,by simp [u]⟩
    · intro a b' g
      by_cases r : a=i <;> by_cases t : b'=i
      · exact r.trans t.symm
      · rw [show u a=e by simp [u,r],show u b'=v b' by simp [u,t]] at g
        exact (m b' g.symm).elim
      · rw [show u b'=e by simp [u,t],show u a=v a by simp [u,r]] at g
        exact (m a g).elim
      · apply hv.1
        simpa [u,r,t] using g
    · intro j
      by_cases t : j=i
      · rw [show u j=e by simp [u,t]];exact he
      · rw [show u j=v j by simp [u,t]];exact hv.2 j

theorem focus_stats (i : Fin k) (s : ℝ) (l : List (Fin k)) (nd : l.Nodup) :
    loadP (focusP i s) l=(if i∈l then s else 0) ∧ pairP (focusP i s) l=0 := by
  induction l with
  | nil=>simp [loadP,pairP]
  | cons j t ih=>
    obtain ⟨g,b⟩:=List.nodup_cons.mp nd
    obtain ⟨h,a⟩:=ih b
    rw [loadP,pairP,h,a]
    by_cases q : j=i
    · subst j;simp [focusP,g]
    · simp [focusP,q,Ne.symm q]

theorem zero_of_sum (h : ∀ i,Prob (p i)) {l : List (Fin k)} (s : loadP p l=0)
    {i : Fin k} (g : i∈l) : p i=0 := by
  induction l with
  | nil=>simp at g
  | cons j t ih=>
    rw [loadP] at s
    rcases List.mem_cons.mp g with rfl|g
    · linarith only [s,(h i).1,(Many38.signs h t).1]
    · exact ih (by linarith only [s,(h j).1,(Many38.signs h t).1]) g

theorem unique_rate (h : ∀ i, Prob (p i)) {l : List (Fin k)} (z : pairP p l=0)
    {i j : Fin k} (hi : i∈l) (hj : j∈l) (a : 0<p i) (b : 0<p j) : i=j := by
  induction l with
  | nil=>simp at hi
  | cons r t ih=>
    rw [pairP] at z
    obtain ⟨w,x,_⟩:=Many38.signs h t
    have f : pairP p t=0:=by linarith only [z,x,mul_nonneg (h r).1 w]
    have g:=mul_eq_zero.mp (show p r*loadP p t=0 by linarith only [z,f])
    rcases List.mem_cons.mp hi with u|u <;> rcases List.mem_cons.mp hj with v|v
    · exact u.trans v.symm
    · subst r
      exact (b.ne' (zero_of_sum h (g.resolve_left a.ne') v)).elim
    · subst r
      exact (a.ne' (zero_of_sum h (g.resolve_left b.ne') u)).elim
    · exact ih f u v

theorem bound (hn : 1000≤n) (hv : Legal v) {e : Chord n} (he : bestEdge e)
    (small : one e≤206/1000) (h : ∀ i,Prob (p i)) (s : loadP p (List.finRange k)≤1) :
    target e (loadP p (List.finRange k))+pairP p (List.finRange k)/75≤costP v p := by
  unfold costP target
  linarith only [penalized h s (by norm_num : (0:ℝ)≤1/50) (point hn hv he small)]

theorem attained (hv : Legal v) {e : Chord n} (he : bestEdge e)
    (i : Fin k) {s : ℝ} (hs : Prob s) :
    (∀ j,Prob (focusP i s j)) ∧ loadP (focusP i s) (List.finRange k)=s ∧
    ∃ u : Plan n k, Legal u ∧ u i=e ∧ costP u (focusP i s)=target e s := by
  have h (j : Fin k) : Prob (focusP i s j):=by
    unfold focusP;split
    · exact hs
    · exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨a,b⟩:=focus_stats i s (List.finRange k) (List.nodup_finRange k)
  rw [if_pos (by simp : i∈List.finRange k)] at a
  obtain ⟨u,g,t⟩:=place hv he.1 i
  refine ⟨h,a,u,g,t,?_⟩
  have f (j : Fin k) (q : 0<focusP i s j) : bill u [j]=one e:=by
    have l : j=i:=by by_contra c;simp [focusP,c] at q
    rw [l,←t];rfl
  rw [costP,sparse h b f,a]
  rfl

theorem equality (hn : 1000≤n) (hv : Legal v) {e : Chord n} (he : bestEdge e)
    (small : one e≤206/1000) (h : ∀ i,Prob (p i)) (s : loadP p (List.finRange k)≤1) :
    costP v p=target e (loadP p (List.finRange k)) ↔
    pairP p (List.finRange k)=0 ∧ ∀ i,0<p i → bestEdge (v i) := by
  constructor
  · intro eq
    have z : pairP p (List.finRange k)=0:=by
      linarith only [eq,bound hn hv he small h s,(Many38.signs h (List.finRange k)).2.1]
    refine ⟨z,?_⟩
    intro i hi
    have a (j : Fin k) (g : 0<p j) : bill v [j]=one (v i):=by
      rw [unique_rate h z (by simp) (by simp) g hi];rfl
    have l : loadP p (List.finRange k)≠0:=fun c=>hi.ne' (zero_of_sum h c (by simp))
    rw [costP,sparse h z a,show bill v []=bare n from rfl,target] at eq
    have b:=mul_left_cancel₀ l (add_left_cancel eq)
    exact ⟨hv.2 i,fun f hf=>b.trans_le (he.2 f hf)⟩
  · rintro ⟨z,g⟩
    have a (i : Fin k) (t : 0<p i) : bill v [i]=one e:=
      le_antisymm ((g i t).2 e he.1) (he.2 _ (hv.2 i))
    rw [costP,sparse h z a]
    rfl

theorem finite_budget (hn : 1000≤n) (hv : Legal v) (i : Fin k) {s : ℝ} (hs : Prob s) :
    ∃ e : Chord n, bestEdge e ∧
      ((∀ j,Prob (focusP i s j)) ∧ loadP (focusP i s) (List.finRange k)=s ∧
        ∃ u : Plan n k, Legal u ∧ u i=e ∧ costP u (focusP i s)=target e s) ∧
      ∀ w : Plan n k, Legal w → ∀ q : Fin k → ℝ, (∀ j,Prob (q j)) →
        loadP q (List.finRange k)=s →
        target e s+pairP q (List.finRange k)/75≤costP w q ∧
        (costP w q=target e s ↔ pairP q (List.finRange k)=0 ∧ ∀ j,0<q j → bestEdge (w j)) := by
  obtain ⟨e,g,c⟩:=exists_best hn
  refine ⟨e,g,attained hv g i hs,?_⟩
  intro w hw q f a
  subst s
  exact ⟨bound hn hw g c f hs.2,equality hn hw g c f hs.2⟩

#print axioms finite_budget
#print axioms place
#print axioms focus_stats
#print axioms unique_rate
#print axioms bound
#print axioms attained
#print axioms equality
end Grid40
end
end LimitPath
