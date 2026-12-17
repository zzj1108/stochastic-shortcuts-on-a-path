import Cone22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

theorem window (f : ℕ→ℕ) {m a t : ℕ} (h:a+t≤m) :
    agg t (fun i=>f (a+i)) ≤ agg m f := by
  obtain ⟨u,eq⟩:=Nat.exists_eq_add_of_le h
  rw [eq,Tail.add,Tail.add f a t];omega

theorem cone_pair {e : Chord n} (ok : admissible e) (es : Net n) {s t i : ℕ}
    (d:s≤residual e es) (ht:t≤s) (hi:i<t) :
    2*t-s-1-2*i ≤ fall e es (e.1.val+i) (e.2.val-s+t) := by
  have a:=span_bound ok es
  unfold span at a
  let u : Fin n := ⟨e.1.val+i,by omega⟩
  let v : Fin n := ⟨e.2.val-s+t,by omega⟩
  have l:=tri es e.1 u e.2
  have k:=tri es u v e.2
  have x:=backbone es e.1 u
  have y:=backbone es v e.2
  have z:=backbone es u e.1
  have w:=backbone es e.2 v
  simp only [residual,gdist,u,v] at d l k x y z w a
  simp only [fall,dist]
  omega

theorem lower {e : Chord n} (ok : admissible e) (es : Net n) {s : ℕ}
    (d:s≤residual e es) : cone s≤marginal e es := by
  have a:=span_bound ok es
  unfold span at a
  have ord : e.1.val+1<e.2.val:=ok
  rw [fall_total]
  refine le_trans ?_ (window _ (a:=e.2.val-s) (t:=s+1) (by omega))
  apply agg_le
  intro t ht
  refine le_trans ?_ (window _ (a:=e.1.val) (t:=t) (by omega))
  apply agg_le
  intro i hi
  exact cone_pair ok es d (by omega) hi

theorem guaranteed (es : Net n) {s m : ℕ} (enough : es.length<m)
    (room : m*s<n) (hs:2≤s) :
    ∃ e : Chord n, admissible e ∧ e∉es ∧ span e=s ∧
      ∀ fs : Net n, (∀ f∈fs, f∈es) → cone s≤marginal e fs := by
  obtain ⟨e,ok,miss,sz,_,eq⟩:=protected_block es enough room hs
  exact ⟨e,ok,miss,sz,fun fs sub=>lower ok fs (eq fs sub).ge⟩

/-- A fixed replacement improves every state in which the chosen edge is active. -/
theorem dominates (es : Net n) {e : Chord n} (ok : admissible e)
    {s m : ℕ} (enough : es.length<m) (room : m*s<n) (hs:2≤s)
    (short : n^2*(span e-1)<4*cone s) :
    ∃ f : Chord n, admissible f ∧ f∉es ∧ span f=s ∧
      ∀ fs : Net n, (∀ g∈fs, g∈es) → saving (e::fs)<saving (f::fs) := by
  obtain ⟨f,b,k,x,h⟩:=guaranteed es enough room hs
  refine ⟨f,b,k,x,?_⟩
  intro fs sub
  have a:=upper e fs
  have z:=Nat.mul_le_mul_left (n^2) (Nat.sub_le_sub_right (span_bound ok fs) 1)
  have r:=h fs sub
  unfold marginal at a r
  omega

theorem sharp_lower {s : ℕ} (hs:2≤s) :
    ∃ e : Chord (s+1), admissible e ∧ residual e []=s ∧ marginal e []=cone s := by
  let e : Chord (s+1) := (⟨0,by omega⟩,⟨s,by omega⟩)
  refine ⟨e,by simp [e,admissible];omega,by simp [residual,gdist,dist,e],?_⟩
  rw [fall_total]
  apply Tail.eqwise
  intro t ht
  apply Tail.eqwise
  intro i hi
  simp only [fall,dist,e]
  omega

#print axioms lower
#print axioms sharp_lower
#print axioms guaranteed
#print axioms dominates
end Reentry.Exchange
