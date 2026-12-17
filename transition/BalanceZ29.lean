import PolyDisk29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

theorem balanceZ29 (p : ℝ) (w : Output4) :
    diag*(rowZ29 (p:ℂ) (embed29 w)).re - m2*(rowA29 (p:ℂ) (embed29 w)).re +
    apply5 hZ (lift28 p w) = 0 := by
  simp only [rowA29,tailA29,rowA29_1,rowA29_2,rowA29_3,rowA29_4,
    rowZ29,tailZ29,rowZ29_1,rowZ29_2,rowZ29_3,rowZ29_4,embed29,←Complex.ofReal_mul,←Complex.ofReal_add,Complex.ofReal_re]
  simp only [apply5,lift28,hZ,mL,mR,sL,sR,qL,qR,tipC,ca,cx,cy,cz,diag,m2,V,τ]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  ring

#print axioms balanceZ29
end
end LimitPath
