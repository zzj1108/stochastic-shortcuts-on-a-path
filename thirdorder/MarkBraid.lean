import Benchmarks
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section
variable {a b : ℝ}

theorem lowerMarkBraid (o : admissible a b) :
    fence leftMark+1/5000000 < braidC leftMark leftMark a b := by
  obtain ⟨ha,hb,hc⟩:=o
  have s0:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (53778363921747932000000*a - 4777767748106116000000*b - 7909432220963575860283))
  have s1:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (6127083071872101782728595649774500000*b - 1793815102683010942520421161016123329))
  have s2:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (168907678987243796000000*a - 4621329990318348000000*b - 27882352907837669580849))
  have s3:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (54629220061638834551555435347970500000*b - 15993702595440771988775091123945422461))
  have s4:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (148993048671243796000000*a + 11593537469681652000000*b - 29182623436122089580849))
  have s5:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (19453300711828141135524768949323500000*b - 5695310070179624031682036228465526237))
  have s6:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (1))
  have s7:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (1))
  simp only [leftMark,fence,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
    lineS,lineU,pairSum,charge,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7]
#print axioms lowerMarkBraid
end
end LimitPath
