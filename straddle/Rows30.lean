import Bounds30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p A B M N C E F I J K a x y z ε : ℝ}

theorem stepA30 (hp : Range30 p) (h : Weights30 p A B M N C E F I J K)
    (ha : |a|≤ε) (hx : |x|≤ε) (hy : |y|≤ε) (hz : |z|≤ε) :
    |(1-(A+C+E+F)/5)*a+(2*C/5)*x+(2*E/5)*y+(2*F/5)*z| ≤ 3/4*ε := by
  obtain ⟨v,w⟩:=hp
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩:=h
  have hf:=abs_le.mp h13
  refine row30 ?_ ?_ ?_ ?_ ha hx hy hz
  · linarith
  · linarith
  · linarith
  · rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<5)]
    linarith

theorem stepX30 (hp : Range30 p) (h : Weights30 p A B M N C E F I J K)
    (ha : |a|≤ε) (hx : |x|≤ε) (hy : |y|≤ε) (hz : |z|≤ε) :
    |(1-4*(B+C+I+J)/7)*x+(4*I/7)*y+(4*J/7)*z+(2*C/7)*a| ≤ 3/4*ε := by
  obtain ⟨v,w⟩:=hp
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩:=h
  have hf:=abs_le.mp h13
  refine row30 ?_ ?_ ?_ ?_ hx hy hz ha
  · linarith
  · linarith
  · linarith
  · rw [abs_of_nonneg (show 0≤2*C/7 by linarith)]
    linarith

theorem stepY30 (hp : Range30 p) (h : Weights30 p A B M N C E F I J K)
    (ha : |a|≤ε) (hx : |x|≤ε) (hy : |y|≤ε) (hz : |z|≤ε) :
    |(1-2*(M+E+I+K)/5)*y+(2*I/5)*x+(2*K/5)*z+(E/5)*a| ≤ 3/4*ε := by
  obtain ⟨v,w⟩:=hp
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩:=h
  have hf:=abs_le.mp h13
  refine row30 ?_ ?_ ?_ ?_ hy hx hz ha
  · linarith
  · linarith
  · linarith
  · rw [abs_of_nonneg (show 0≤E/5 by linarith)]
    linarith

theorem stepZ30 (hp : Range30 p) (h : Weights30 p A B M N C E F I J K)
    (ha : |a|≤ε) (hx : |x|≤ε) (hy : |y|≤ε) (hz : |z|≤ε) :
    |(1-2*(N+F+J+K)/5)*z+(2*J/5)*x+(2*K/5)*y+(F/5)*a| ≤ 3/4*ε := by
  obtain ⟨v,w⟩:=hp
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19⟩:=h
  have hf:=abs_le.mp h13
  refine row30 ?_ ?_ ?_ ?_ hz hx hy ha
  · linarith
  · linarith
  · linarith
  · rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<5)]
    linarith

#print axioms stepA30
#print axioms stepX30
#print axioms stepY30
#print axioms stepZ30
end
end LimitPath
