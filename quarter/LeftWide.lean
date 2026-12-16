import Trials
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section

private theorem amountLeftWide : mid15.cost (9/50) (9/50)+(1/20000) = -3518718232281681282797/10000000000000000000000 := by
  norm_num [mid15,Trial15.cost,skewC,shortT,thetaCost,selfCost,crossCost,flange,outerPair,
    tent,lineS,lineU,part,gain]

theorem checkLeftWide : wide15 mid15 (9/50) (9/50) (1/20000) := by
  rintro a b ⟨ha,hb,hc⟩
  rw [amountLeftWide]
  have s0:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (53566373092000000*a - 4240152540000000*b - 8385173279184213))
  have s1:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (3946552375344417388000000*b - 1092276724567906138431149))
  have s2:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (168821119276000000*a - 2966457620000000*b - 29304443567552639))
  have s3:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (440848616736172834396000000*b - 122012500635412469468944433))
  have s4:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (152105119276000000*a + 14093542380000000*b - 31043185251552639))
  have s5:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (17379443125954475348000000*b - 4810061168130832232784979))
  have s6:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (1))
  have s7:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (1))
  simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
    lineS,lineU,pairSum,charge,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7]
#print axioms checkLeftWide
end
end LimitPath
