import Trials
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section

private theorem amountRightWide : mid15.cost highCut highCut+(1/20000) = -1020473797467717667263523764273131367236641/3000000000000000000000000000000000000000000 := by
  norm_num [mid15,highCut,Trial15.cost,skewC,shortT,thetaCost,selfCost,crossCost,flange,outerPair,
    tent,lineS,lineU,part,gain]

theorem checkRightWide : wide15 mid15 highCut highCut (1/20000) := by
  rintro a b ⟨ha,hb,hc⟩
  rw [amountRightWide]
  have s0:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (1075576573102069036380254595269600000*a - 95579660367526534244596381671200000*b - 158167170598687894102093587118560359))
  have s1:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (40843343859206542064213257804619883880123365256666784522399000000*b - 11959090002587194831998207056361688859051391094748956487623847949))
  have s2:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (3378155435055344774751888185808800000*a - 92501298753484983535378345013600000*b - 557582785040458486386366370520081077))
  have s3:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (364191759753659858705419710229783422988309219760165547701591000000*b - 106636761261970911741831992558573446759995331104573478089200506541))
  have s4:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (2979723061402897257878784985808800000*a + 231756116044768824480513654986400000*b - 583568766917896345300873021554481077))
  have s5:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (129688465441317968879626016336875374356077794015433053567197000000*b - 37973288457522103401168205198701792655295696415542865360670981347))
  have s6:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (1))
  have s7:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (1))
  simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
    lineS,lineU,pairSum,charge,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7]
#print axioms checkRightWide
end
end LimitPath
