import Trials
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section

private theorem amountNewQuarterWide : last15.cost (1/4) (1/4)+(17/50000) = -1332104043201161533/4000000000000000000 := by
  norm_num [last15,Trial15.cost,skewC,shortT,thetaCost,selfCost,crossCost,flange,outerPair,
    tent,lineS,lineU,part,gain]

theorem checkNewQuarterWide : wide15 last15 (1/4) (1/4) (17/50000) := by
  rintro a b ⟨ha,hb,hc⟩
  rw [amountNewQuarterWide]
  have s0:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (344953316000000*a - 32822268000000*b - 48642152821999))
  have s1:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (14826235742337000000*b - 4490148133561217531))
  have s2:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (1080859948000000*a - 36466804000000*b - 172515324465997))
  have s3:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (1491406383491363000000*b - 451674637658065910569))
  have s4:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (940859948000000*a + 63533196000000*b - 179024744465997))
  have s5:=mul_nonneg (show 0≤2*a by linarith) (sq_nonneg (531901253497121000000*b - 161087114799942366023))
  have s6:=mul_nonneg (show 0≤a - 3*b + 1 by linarith) (sq_nonneg (1))
  have s7:=mul_nonneg (show 0≤-3*a + 3*b by linarith) (sq_nonneg (1))
  simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
    lineS,lineU,pairSum,charge,part,gain]
  linarith only [s0,s1,s2,s3,s4,s5,s6,s7]
#print axioms checkNewQuarterWide
end
end LimitPath
