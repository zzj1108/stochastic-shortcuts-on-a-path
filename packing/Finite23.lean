import PackingMain
import Relative
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}

variable {n : ℕ} {w : Plan n 3} {ε : ℝ}

def VertexEnd23 (w : Plan n 3) (x : Fin n) := ∃ i, x=(w i).1 ∨ x=(w i).2
def VertexFour23 (w : Plan n 3) (d : ℝ) : Prop :=
  ∃ a b c f : Fin n, VertexEnd23 w a ∧ VertexEnd23 w b ∧
    VertexEnd23 w c ∧ VertexEnd23 w f ∧
    (a.val:ℝ)+d<b.val ∧ (b.val:ℝ)+d<c.val ∧ (c.val:ℝ)+d<f.val

theorem to_index23 (g : End23 (draw w) x) :
    ∃ j, VertexEnd23 w j ∧ x=pt n j.val := by
  obtain ⟨i,h|h⟩:=g
  · exact ⟨_,⟨i,Or.inl rfl⟩,h⟩
  · exact ⟨_,⟨i,Or.inr rfl⟩,h⟩

theorem indices23 (hn : 0<n) (h : Four23 (draw w) (p/100000)) :
    VertexFour23 w ((n:ℝ)*p/100000) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,i,j,k⟩:=h
  obtain ⟨a0,l,rfl⟩:=to_index23 ha
  obtain ⟨b0,m,rfl⟩:=to_index23 hb
  obtain ⟨c0,g,rfl⟩:=to_index23 hc
  obtain ⟨d0,t0,rfl⟩:=to_index23 hd
  have f (x y : Fin n) (u0 : pt n x.val+p/100000<pt n y.val) :
      (x.val:ℝ)+(n:ℝ)*p/100000<y.val := by
    have h0 : (0:ℝ)<n:=by exact_mod_cast hn
    unfold pt at u0
    have q:=mul_lt_mul_of_pos_right u0 h0
    rw [add_mul,div_mul_cancel₀ _ h0.ne',div_mul_cancel₀ _ h0.ne'] at q
    linarith only [q]
  exact ⟨a0,b0,c0,d0,l,m,g,t0,f _ _ i,f _ _ j,f _ _ k⟩

theorem finite_near23 (hn : 5≤n) (hp : 0<p) (hq : p≤1) (o : Near w p ε)
    (size : 45*p/(n:ℝ)+ε≤p^3/4000) : VertexFour23 w ((n:ℝ)*p/100000) := by
  apply indices23 (by omega)
  apply packing23 hp hq (drawn o.1)
  intro v g
  have z:=scaled_transfer (r:=2) (by norm_num : 3≤2*2) hn ⟨hp.le,hq⟩ o g
  norm_num at z
  rw [show 3*p*15/(n:ℝ)=45*p/n by ring] at z
  linarith only [size,z]

theorem finite_packing23 (hp : 0<p) (hq : p≤1) (o : Near w p 0)
    (size : 180000≤(n:ℝ)*p^2) : VertexFour23 w ((n:ℝ)*p/100000) := by
  have f : (180000:ℝ)≤n:=size.trans (by
    have h : p^2≤1:=by linarith only [mul_nonneg (sub_nonneg.mpr hq) (show 0≤1+p by linarith)]
    simpa using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n))
  have y : 180000≤n:=by exact_mod_cast f
  apply finite_near23 (by omega) hp hq o
  rw [add_zero,div_le_iff₀ (by linarith : (0:ℝ)<n)]
  linarith only [mul_le_mul_of_nonneg_left size hp.le]

#print axioms finite_near23
#print axioms finite_packing23
end
end LimitPath
