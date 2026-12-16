import ConvexB
import Faces
import Diagonal
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section

variable {a b p : ℝ}

def OptimalB (p a b : ℝ) := admissible a b ∧ ∀ x y, admissible x y →
    braidC p p a b≤braidC p p x y

theorem off_diagonal (hp : 0<p) (hq : p≤1) (o : OptimalB p a b) : a<b := by
  obtain ⟨⟨ha,hb,hc⟩,h⟩:=o
  rcases hb.lt_or_eq with e|e
  · exact e
  subst b
  have t : a≤1/2:=by linarith
  apply False.elim
  apply not_le.mpr (diagonal_loss ha t hp hq)
  apply h
  have u : 0≤1-2*a:=by linarith
  have s : 0≤p/20:=by linarith
  have z : 0≤a+2*a^2:=by positivity
  have r:=mul_le_mul_of_nonneg_left (show p/20≤1/20 by linarith) z
  have g:=mul_le_mul_of_nonneg_left (show p/20≤1/20 by linarith) u
  have w:=mul_nonneg ha u
  refine ⟨by linarith,?_,?_⟩
  · linarith only [mul_nonneg z s,mul_nonneg u s]
  · linarith only [g,u]

theorem strict_braid (hp : 0<p) (hq : p≤1/2) (o : OptimalB p a b) :
    0<a ∧ a<b ∧ 3*b<1+a := by
  have j:=off_diagonal hp (by linarith) o
  obtain ⟨⟨ha,_,hc⟩,h⟩:=o
  refine ⟨lt_of_le_of_ne ha ?_,j,lt_of_le_of_ne hc ?_⟩
  · intro e
    subst a
    apply not_le.mpr (endpoint_loss j (by linarith) hp hq)
    exact h _ _ ⟨by linarith,by linarith,by linarith⟩
  · intro e
    have f : b=(1+a)/3:=by linarith
    subst b
    apply not_le.mpr (spacing_loss ha (by linarith) hp hq)
    exact h _ _ ⟨ha,by linarith,by linarith⟩

theorem unique_braid (hp : 0<p) (hq : p≤1/2) : ∃! t : ℝ × ℝ, OptimalB p t.1 t.2 := by
  obtain ⟨w,⟨x,y,g,rfl⟩,s⟩:=family_min wide_compact wide_exists p
  have f : OptimalB p x y := by
    refine ⟨g,?_⟩
    intro c d h
    have e:=s _ ⟨_,_,h,rfl⟩
    rw [(formula g p).2,(formula h p).2] at e
    exact le_of_mul_le_mul_left (le_of_add_le_add_left e) hp
  refine ⟨(x,y),f,?_⟩
  rintro ⟨c,d⟩ k
  change OptimalB p c d at k
  have m : admissible ((x+c)/2) ((y+d)/2):=by
    obtain ⟨i,j,l⟩:=g
    obtain ⟨u,v,z⟩:=k.1
    exact ⟨by linarith,by linarith,by linarith⟩
  have z:=midpoint_ineq g k.1 hp.le hq
  unfold deficit at z
  have t : (x-c)^2+(y-d)^2≤0 :=by linarith only [z,k.2 _ _ m,f.2 _ _ m]
  have e : (x-c)^2=0 :=by linarith only [t,sq_nonneg (x-c),sq_nonneg (y-d)]
  have l : (y-d)^2=0 :=by linarith only [t,sq_nonneg (x-c),sq_nonneg (y-d)]
  exact Prod.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp e)).symm
    (sub_eq_zero.mp (sq_eq_zero_iff.mp l)).symm

theorem optimal_of_best (hp : 0<p) (g : admissible a b) (o : Best (strip a b) p) : OptimalB p a b := by
  refine ⟨g,?_⟩
  intro c d h
  have e:=o.2 _ (formula h p).1
  rw [(formula g p).2,(formula h p).2] at e
  exact le_of_mul_le_mul_left (le_of_add_le_add_left e) hp

theorem unequal (hp : 0<p) (hq : p≤1/2) (ha : 0≤a) (ht : a≤1/2) :
    ¬Best (strip a ((1+a)/3)) p := by
  intro h
  have e:=strict_braid hp hq (optimal_of_best hp ⟨ha,by linarith,by linarith⟩ h)
  linarith [e.2.2]
#print axioms off_diagonal
#print axioms strict_braid
#print axioms unique_braid
#print axioms unequal
end
end LimitPath
