import Trials
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section

private theorem amountInsideHub : mid15.cost (9/50) highCut+(1/20000) = -8648057186512235133322469467293/25000000000000000000000000000000 := by
  norm_num [mid15,highCut,Trial15.cost,skewC,shortT,thetaCost,selfCost,crossCost,flange,outerPair,
    tent,lineS,lineU,part,gain]

theorem checkInsideHub : outer15 mid15 (9/50) highCut (1/20000) := by
  rintro a x y z ⟨ha,hx,hy,hz,ht⟩
  rw [amountInsideHub]
  rcases le_total x (1/2) with side|side
  · have s0:=mul_nonneg (show 0≤1/2 - a by linarith) (sq_nonneg (a - 201991/1000000))
    have s1:=mul_nonneg (show 0≤x by linarith) (sq_nonneg (694731/1000000 - x))
    have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (7879/10000 - y))
    have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (854957/1000000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1/2 by linarith) (sq_nonneg (-a + x - 24637/50000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 585909/1000000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 326483/500000))
    have s7:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 93169/1000000))
    have s8:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 80113/500000))
    have s9:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 67057/1000000))
    have s10:=sq_nonneg (40548372046890508778400000*a - 5145200000000000000000000*x + 1372588479619781380000000*y + 1951030725773317636800000*z - 7365397786148856017391353)
    have s11:=sq_nonneg (270864071852877423069307028227489404656800000*x - 74123247233693829467240588883727966340000000*y - 42949735434996114746326454955853509350400000*z - 93056118881519603666823810796787721403111847)
    have s12:=sq_nonneg (644736862511957226783669867032322566952419310518079735044000000*y - 414332556351148061595621769616268397011353041619746346724000000*z - 153754375186539856324024203260557457763461904323221064391764183)
    have s13:=sq_nonneg (59770827593349124166721275448631123353821736705504736347092248525645446724000000*z - 51101375725448973777449076769926303317651595971367584947306892269166584562312717)
    simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]
  · have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 201991/1000000))
    have s1:=mul_nonneg (show 0≤x - 1/2 by linarith) (sq_nonneg (694731/1000000 - x))
    have s2:=mul_nonneg (show 0≤y - 1/2 by linarith) (sq_nonneg (7879/10000 - y))
    have s3:=mul_nonneg (show 0≤z - 1/2 by linarith) (sq_nonneg (854957/1000000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 24637/50000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 585909/1000000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 326483/500000))
    have s7:=mul_nonneg (show 0≤x - y + 1/2 by linarith) (sq_nonneg (-x + y - 93169/1000000))
    have s8:=mul_nonneg (show 0≤x - z + 1/2 by linarith) (sq_nonneg (-x + z - 80113/500000))
    have s9:=mul_nonneg (show 0≤y - z + 1/2 by linarith) (sq_nonneg (-y + z - 67057/1000000))
    have s10:=sq_nonneg (3060434390407308778400000*a - 145200000000000000000000*x + 1372588479619781380000000*y + 1951030725773317636800000*z - 3266826770978157966191353)
    have s11:=sq_nonneg (43245666534501761958532839801794004656800000*x - 9859012722402738188859915364942966340000000*y - 6916664786052322424457817245936709350400000*z - 16362759782821154848927133266829121811311847)
    have s12:=sq_nonneg (489112767103005233188848900014185821160058978773919735044000000*y - 130857008030798113916894634243312923865447303133354346724000000*z - 273495094963124021522854352411619728857682842979280150989014183)
    have s13:=sq_nonneg (58129705737140209382360107123461741803596815603860761139467250814653228908000000*z - 49698329391486333191582184922682023980223385604719851491823975596919216648614239)
    simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]

theorem companionInsideHub : inner15 mid15 (9/50) highCut (1/20000) := by
  unfold inner15
  rw [amountInsideHub]
  norm_num [edge15,highCut,treeC,lineS,lineT,lineU,part,gain,charge,gap3]
#print axioms companionInsideHub
#print axioms checkInsideHub
end
end LimitPath
