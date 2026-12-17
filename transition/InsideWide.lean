import Trials
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section

private theorem amountInsideWide : mid15.cost (9/50) highCut+(1/20000) = -8648057186512235133322469467293/25000000000000000000000000000000 := by
  norm_num [mid15,highCut,Trial15.cost,skewC,shortT,thetaCost,selfCost,crossCost,flange,outerPair,
    tent,lineS,lineU,part,gain]

theorem checkInsideWide : wide15 mid15 (9/50) highCut (1/20000) := by
  rintro a b ⟨ha,hb,hc⟩
  rw [amountInsideWide]
  have s0:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (25162100854616686132500000*a - 2114240089486218436000000*b - 3817808098283563866764463))
  have s1:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (1877720041283831335825452118138991746342000000*b - 535071322183064672199120485931392599783155909))
  have s2:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (79169303522140933397500000*a - 1781101835838155308000000*b - 13400294104518238632293389))
  have s3:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (16432882502529579996889821303921880717078000000*b - 4682680959174571280264669381103386173905653181))
  have s4:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (23516748800878498632500000*a + 2008069605969469064000000*b - 4703450938496930790889463))
  have s5:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (59002189378490566500937906387250598374000000*b - 16813144057946893471933799785540877251614573))
  have s6:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (1))
  have s7:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (1))
  simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
    lineS,lineU,pairSum,charge,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7]
#print axioms checkInsideWide
end
end LimitPath
