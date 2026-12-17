import Law22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

variable {e : Chord n}

theorem isometric (ok : admissible e) (es : Net n) (h : residual e es=span e)
    {i j : ℕ} (l:e.1.val≤i) (ij:i≤j) (r:j≤e.2.val) :
    dist es i j=j-i := by
  let x:Fin n:=⟨i,by omega⟩
  let y:Fin n:=⟨j,by omega⟩
  have p:=tri es e.1 x e.2
  have q:=tri es x y e.2
  have a:=backbone es e.1 x
  have b:=backbone es x y
  have c:=backbone es y e.2
  simp only [gdist,residual,span,x,y] at p q a b c h
  unfold admissible at ok
  omega

/-- Embed any internal nonedge of a pristine path segment. -/
theorem inside_gain {A s x y : ℕ} (f : Chord n) (es : Net n)
    (left:f.1.val=A+x) (right:f.2.val=A+y) (room:A+s<n)
    (iso : ∀ i j, A≤i → i≤j → j≤A+s → dist es i j=j-i) :
    Tail.total [(x,y)] (s+1)≤marginal f es := by
  rw [fall_total]
  refine le_trans ?_ (window _ (a:=A) (t:=s+1) (by omega))
  apply agg_le
  intro j hj
  refine le_trans ?_ (window _ (a:=A) (t:=j) (by omega))
  apply agg_le
  intro i hi
  have r:=iso (A+i) (A+j) (by omega) (by omega) (by omega)
  have u : A+i<n:=by omega
  have v : A+j<n:=by omega
  have a:=backbone es ⟨A+i,u⟩ f.1
  have b:=backbone es ⟨A+i,u⟩ f.2
  have c:=backbone es f.1 ⟨A+j,v⟩
  have d:=backbone es f.2 ⟨A+j,v⟩
  simp only [gdist,left,right,Nat.add_sub_add_left] at a b c d
  unfold fall
  rw [r, Nat.add_sub_add_left]
  apply Nat.sub_le_sub_left
  simp only [Tail.d,dist,r,left,right,Nat.add_sub_add_left]
  exact min_le_min (by omega) (min_le_min (Nat.add_le_add (Nat.add_le_add_right a 1) d)
    (Nat.add_le_add (Nat.add_le_add_right b 1) c))

theorem insert_block (es : Net n) {s m x y : ℕ} (enough:es.length<m)
    (room:m*s<n) (sep:x+1<y) (fit:y≤s) :
    ∃ f : Chord n, admissible f ∧ f∉es ∧ span f=y-x ∧
    ∀ fs : Net n, (∀ a∈fs, a∈es) → Tail.total [(x,y)] (s+1)≤marginal f fs := by
  obtain ⟨e,ok,_,len,_,h⟩:=protected_block es enough room (by omega)
  have it : e.1.val+s=e.2.val:=by unfold span at len;omega
  let f : Chord n:=(⟨e.1.val+x,by omega⟩,⟨e.1.val+y,by omega⟩)
  have iso (fs : Net n) (sub:∀ a∈fs,a∈es) (i j:ℕ) (l:e.1.val≤i) (ij:i≤j)
      (r:j≤e.1.val+s) : dist fs i j=j-i :=
    isometric ok fs ((h fs sub).trans len.symm) l ij (by omega)
  have non : f∉es := by
    intro z
    have t : gdist es f.1 f.2≤1 :=
      (shortest es f.1 f.2).2 _ (Walk.cons (member f es z).1 (Walk.nil _))
    have w:=iso es (fun _ v=>v) f.1.val f.2.val (by simp [f]) (by simp [f];omega)
      (by simp [f];omega)
    simp only [gdist,f] at w t
    omega
  refine ⟨f,by simp [admissible,f];omega,non,by simp [span,f,Nat.add_sub_add_left],?_⟩
  intro fs sub
  exact inside_gain f fs (A:=e.1.val) rfl rfl (by omega) (iso fs sub)

#print axioms insert_block
end Reentry.Exchange
