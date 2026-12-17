import Trials
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section

private theorem amountNewQuarterHub : last15.cost (1/4) (1/4)+(153/250000) = -1331016043201161533/4000000000000000000 := by
  norm_num [last15,Trial15.cost,skewC,shortT,thetaCost,selfCost,crossCost,flange,outerPair,
    tent,lineS,lineU,part,gain]

theorem checkNewQuarterHub : outer15 last15 (1/4) (1/4) (153/250000) := by
  rintro a x y z ⟨ha,hx,hy,hz,ht⟩
  rw [amountNewQuarterHub]
  rcases le_total x (1/2) with side|side
  · have s0:=mul_nonneg (show 0≤1/2 - a by linarith) (sq_nonneg (a - 39899/200000))
    have s1:=mul_nonneg (show 0≤x by linarith) (sq_nonneg (167829/250000 - x))
    have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (784413/1000000 - y))
    have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (215709/250000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1/2 by linarith) (sq_nonneg (-a + x - 471821/1000000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 292459/500000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 663341/1000000))
    have s7:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 113097/1000000))
    have s8:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 1197/6250))
    have s9:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 78423/1000000))
    have s10:=sq_nonneg (379339268000000*a - 53410368000000*x + 12228192000000*y + 17640828000000*z - 64633858226219)
    have s11:=sq_nonneg (38010013633092000000*x - 12105545083412000000*y - 6194063770512000000*z - 10676535957502709971)
    have s12:=sq_nonneg (59289648624331110836000000*y - 41027323276019252340000000*z - 11107616557941832304740757)
    have s13:=sq_nonneg (148646900193248205355741000000*z - 128257967828374758332743835369)
    simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]
  · have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 39899/200000))
    have s1:=mul_nonneg (show 0≤x - 1/2 by linarith) (sq_nonneg (167829/250000 - x))
    have s2:=mul_nonneg (show 0≤y - 1/2 by linarith) (sq_nonneg (784413/1000000 - y))
    have s3:=mul_nonneg (show 0≤z - 1/2 by linarith) (sq_nonneg (215709/250000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 471821/1000000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 292459/500000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 663341/1000000))
    have s7:=mul_nonneg (show 0≤x - y + 1/2 by linarith) (sq_nonneg (-x + y - 113097/1000000))
    have s8:=mul_nonneg (show 0≤x - z + 1/2 by linarith) (sq_nonneg (-x + z - 1197/6250))
    have s9:=mul_nonneg (show 0≤y - z + 1/2 by linarith) (sq_nonneg (-y + z - 78423/1000000))
    have s10:=sq_nonneg (11779756000000*a - 1803456000000*x + 4076064000000*y + 5880276000000*z - 9410248742073)
    have s11:=sq_nonneg (25669483238004000000*x - 7043124305844000000*y - 4271267408544000000*z - 8022217096142603227)
    have s12:=sq_nonneg (5265373881830801204000000*y - 1537146641296150260000000*z - 2803923318417540434123973)
    have s13:=sq_nonneg (1614028669279256265562717000000*z - 1392643727852204534497243208853)
    simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]

theorem companionNewQuarterHub : inner15 last15 (1/4) (1/4) (153/250000) := by
  unfold inner15
  rw [amountNewQuarterHub]
  norm_num [edge15,highCut,treeC,lineS,lineT,lineU,part,gain,charge,gap3]
#print axioms companionNewQuarterHub
#print axioms checkNewQuarterHub
end
end LimitPath
