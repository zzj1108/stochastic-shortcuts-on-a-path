import PolyDisk29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

theorem balanceA29 (p : ℝ) (w : Output4) :
    3*diag*(rowA29 (p:ℂ) (embed29 w)).re - m2*((rowX29 (p:ℂ) (embed29 w)).re+
    (rowY29 (p:ℂ) (embed29 w)).re+
    (rowZ29 (p:ℂ) (embed29 w)).re) +
    apply5 hA (lift28 p w) = 0 := by
  simp only [rowA29,tailA29,rowA29_1,rowA29_2,rowA29_3,rowA29_4,
    rowX29,tailX29,rowX29_1,rowX29_2,rowX29_3,rowX29_4,
    rowY29,tailY29,rowY29_1,rowY29_2,rowY29_3,rowY29_4,
    rowZ29,tailZ29,rowZ29_1,rowZ29_2,rowZ29_3,rowZ29_4,embed29,←Complex.ofReal_mul,←Complex.ofReal_add,Complex.ofReal_re]
  simp only [apply5,lift28,hA,mL,mR,sL,sR,qL,qR,tipC,ca,cx,cy,cz,diag,m2,V,τ]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  ring

#print axioms balanceA29
end
end LimitPath
