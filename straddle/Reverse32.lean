import HubData32
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace LimitPath
noncomputable section
namespace Spread32


theorem reverse_numbers :
    basePrice Htab ≤ basePrice Wtab + 5/10^34 ∧
    646/10^6 ≤ (A Htab+B Htab+C Htab)-(A Wtab+B Wtab+C Wtab) := by
  norm_num [basePrice,bill,P,Htab,Wtab,A,B,C,slope]

theorem uniform_residue {v : Table} (o : Bounded v) {h : ℝ}
    (l : 0≤h) (r : h≤1/10^10) : |residue v (-h) (-h) (-h)| ≤ 6*h^2 := by
  obtain ⟨a,b,c,d,e,f,g⟩:=o
  have i : |-h|≤h:=by rw [abs_neg,abs_of_nonneg l]
  have k : InUnit (P+ -h):=⟨by linarith [P_ok],by linarith [P_ok]⟩
  rw [expand,show 6*h^2=3*(2*h^2) by ring]
  exact three (prod_bound i i (mix_bound k a b c d e f g))
    (prod_bound i i (mix_bound p_unit a c b e d f g))
    (prod_bound i i (mix_bound p_unit b c a f d e g))

theorem reversal {h : ℝ} (l : 1/10^30≤h) (r : h≤1/10^10) :
    bill Htab (P-h) (P-h) (P-h) + h/10000 ≤ bill Wtab (P-h) (P-h) (P-h) := by
  have j : 0≤h:=by linarith
  have o : Bounded Htab :=by norm_num [Bounded,Htab,InUnit]
  have w : Bounded Wtab :=by norm_num [Bounded,Wtab,InUnit]
  have f:=(abs_le.mp (uniform_residue o j r)).2
  have g:=(abs_le.mp (uniform_residue w j r)).1
  unfold residue lin at f g
  rw [sub_eq_add_neg P h]
  linarith only [f,g,reverse_numbers.1,mul_le_mul_of_nonneg_right reverse_numbers.2 j,
                 mul_le_mul_of_nonneg_right r j,l]

#print axioms reversal
end Spread32
end
end LimitPath
