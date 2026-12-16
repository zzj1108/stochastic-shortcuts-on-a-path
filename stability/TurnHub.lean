import Trials
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section

private theorem amountTurnHub : early15.cost (9/50) (9/50)+(0) = -879718355092725857195798044773897017/2500000000000000000000000000000000000 := by
  norm_num [early15,Trial15.cost,skewC,shortT,thetaCost,selfCost,crossCost,flange,outerPair,
    tent,lineS,lineU,part,gain]

theorem checkTurnHub : outer15 early15 (9/50) (9/50) (0) := by
  rintro a x y z ⟨ha,hx,hy,hz,ht⟩
  rw [amountTurnHub]
  rcases le_total x (1/2) with side|side
  · have s0:=mul_nonneg (show 0≤1/2 - a by linarith) (sq_nonneg (a - 101471/500000))
    have s1:=mul_nonneg (show 0≤x by linarith) (sq_nonneg (352517/500000 - x))
    have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (78911/100000 - y))
    have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (8509/10000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1/2 by linarith) (sq_nonneg (-a + x - 125523/250000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 73271/125000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 323979/500000))
    have s7:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 21019/250000))
    have s8:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 72933/500000))
    have s9:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 6179/100000))
    have s10:=sq_nonneg (1026064786000000*a - 123954000000000*x + 35328880000000*y + 49743479600000*z - 191045268013213)
    have s11:=sq_nonneg (2787967834867154000000*x - 699240232462680000000*y - 424323111714051600000*z - 1052780811412126232999)
    have s12:=sq_nonneg (91302620897360053026569360000*y - 56415375447576211963086864000*z - 24044318513978936777780393773)
    have s13:=sq_nonneg (12448136060007607576435140985791080000*z - 10592155485863778522956168895973976243)
    simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]
  · have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 101471/500000))
    have s1:=mul_nonneg (show 0≤x - 1/2 by linarith) (sq_nonneg (352517/500000 - x))
    have s2:=mul_nonneg (show 0≤y - 1/2 by linarith) (sq_nonneg (78911/100000 - y))
    have s3:=mul_nonneg (show 0≤z - 1/2 by linarith) (sq_nonneg (8509/10000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 125523/250000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 73271/125000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 323979/500000))
    have s7:=mul_nonneg (show 0≤x - y + 1/2 by linarith) (sq_nonneg (-x + y - 21019/250000))
    have s8:=mul_nonneg (show 0≤x - z + 1/2 by linarith) (sq_nonneg (-x + z - 72933/500000))
    have s9:=mul_nonneg (show 0≤y - z + 1/2 by linarith) (sq_nonneg (-y + z - 6179/100000))
    have s10:=sq_nonneg (70264786000000*a + 1046000000000*x + 35328880000000*y + 49743479600000*z - 85202554413213)
    have s11:=sq_nonneg (30278131990952242000000*x - 6372217005275640000000*y - 4777190146635766800000*z - 12253830231763319908927)
    have s12:=sq_nonneg (22535987295393996669523120000*y - 5843000586289200435562288000*z - 12811571365984525004923648591)
    have s13:=sq_nonneg (12076029254013000400969696310930360000*z - 10275492870217292099020240412728205831)
    simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]

theorem companionTurnHub : inner15 early15 (9/50) (9/50) (0) := by
  unfold inner15
  rw [amountTurnHub]
  norm_num [edge15,highCut,treeC,lineS,lineT,lineU,part,gain,charge,gap3]
#print axioms companionTurnHub
#print axioms checkTurnHub
end
end LimitPath
