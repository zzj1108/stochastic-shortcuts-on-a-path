import Iterate30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {f g : ℝ→ℝ}

theorem gl_poly30 (hf : Poly28 f) (hg : Poly28 g) : Poly28 (fun p=>gl (f p) (g p)) := by
  simp only [gl,div_eq_mul_inv,pow_two]
  exact ((((Poly28.const 2).mul hf).mul ((Poly28.const 1).sub hf)).sub (hg.sub hf)).add
    (((Poly28.const 3).mul ((hg.sub hf).mul (hg.sub hf))).mul (Poly28.const _))

theorem gr_poly30 (hf : Poly28 f) (hg : Poly28 g) : Poly28 (fun p=>gr (f p) (g p)) := by
  simp only [gr,div_eq_mul_inv,pow_two]
  exact ((((Poly28.const (-2)).mul hg).mul ((Poly28.const 1).sub hg)).add (hg.sub hf)).sub
    (((Poly28.const 3).mul ((hg.sub hf).mul (hg.sub hf))).mul (Poly28.const _))

theorem free_poly30 {u : ℝ→Output4} (h : OutPoly28 u) :
    OutPoly28 (fun p=>free30 p (u p)) := by
  obtain ⟨a,x,y,z⟩:=h
  have t:=Poly28.id
  have q:=(Poly28.const 1).sub t
  have i:=((gl_poly30 a x).add (q.mul (gl_poly30 a y))).add ((q.mul q).mul (gl_poly30 a z))
  have j:=((gr_poly30 a x).add (t.mul (gl_poly30 x y))).add ((t.mul q).mul (gl_poly30 x z))
  have k:=((q.mul (gr_poly30 a y)).add (t.mul (gr_poly30 x y))).add (t.mul (gl_poly30 y z))
  have r:=(((q.mul q).mul (gr_poly30 a z)).add ((t.mul q).mul (gr_poly30 x z))).add
    (t.mul (gr_poly30 y z))
  simp only [OutPoly28,free30,ga,gx,gy,gz,div_eq_mul_inv,pow_two]
  exact ⟨a.sub (i.mul (Poly28.const _)),x.sub (((Poly28.const 4).mul j).mul (Poly28.const _)),
    y.sub (((Poly28.const 2).mul k).mul (Poly28.const _)),
    z.sub (((Poly28.const 2).mul r).mul (Poly28.const _))⟩

theorem walk_poly30 (n : ℕ) : OutPoly28 (walk30 n) := by
  induction n with
  | zero => exact ⟨Poly28.const (1/5),Poly28.const (72/100),Poly28.const (79/100),Poly28.const (86/100)⟩
  | succ n h => exact free_poly30 h

#print axioms walk_poly30
end
end LimitPath
