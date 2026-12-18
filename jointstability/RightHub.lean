import Trials
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section

private theorem amountRightHub : mid15.cost highCut highCut+(1/20000) = -1020473797467717667263523764273131367236641/3000000000000000000000000000000000000000000 := by
  norm_num [mid15,highCut,Trial15.cost,skewC,shortT,thetaCost,selfCost,crossCost,flange,outerPair,
    tent,lineS,lineU,part,gain]

theorem checkRightHub : outer15 mid15 highCut highCut (1/20000) := by
  rintro a x y z ⟨ha,hx,hy,hz,ht⟩
  rw [amountRightHub]
  rcases le_total x (1/2) with side|side
  · have s0:=mul_nonneg (show 0≤1/2 - a by linarith) (sq_nonneg (a - 8039/40000))
    have s1:=mul_nonneg (show 0≤x by linarith) (sq_nonneg (171167/250000 - x))
    have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (786523/1000000 - y))
    have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (858561/1000000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1/2 by linarith) (sq_nonneg (-a + x - 483693/1000000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 146387/250000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 328793/500000))
    have s7:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 20371/200000))
    have s8:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 173893/1000000))
    have s9:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 36019/500000))
    have s10:=sq_nonneg (501081344680197938158590056934000000*a - 66576750000000000000000000000000000*x + 16633177423818534000000000000000000*y + 23829138527917297957505732466000000*z - 88662869942879252691811495282263019)
    have s11:=sq_nonneg (1505577237426962228859436339959889743757375647035986453778400000*x - 443502868059199992347934123269427853624623986000000000000000000*y - 243356390272381320485645018574223797230807001460862960223200000*z - 473059891897524891002660335097310623658582098018035657237939689)
    have s12:=sq_nonneg (104865775826788326504768642322194201770151845302605416639664777280989070826000000*y - 69736754140561039772188970184992936094141570562686941979392039476907665210000000*z - 22606414483928241786809024351195220509610394735507952107723353775551880456228797)
    have s13:=sq_nonneg (1705086034095889152190323447775956062806957641140724966979777146177824449862681144305660908988105858556000000*z - 1463922073729519643294260964321418604077846685004049003319193909400871452266682472447355154408602892539924479)
    simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]
  · have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 8039/40000))
    have s1:=mul_nonneg (show 0≤x - 1/2 by linarith) (sq_nonneg (171167/250000 - x))
    have s2:=mul_nonneg (show 0≤y - 1/2 by linarith) (sq_nonneg (786523/1000000 - y))
    have s3:=mul_nonneg (show 0≤z - 1/2 by linarith) (sq_nonneg (858561/1000000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 483693/1000000))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 146387/250000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 328793/500000))
    have s7:=mul_nonneg (show 0≤x - y + 1/2 by linarith) (sq_nonneg (-x + y - 20371/200000))
    have s8:=mul_nonneg (show 0≤x - z + 1/2 by linarith) (sq_nonneg (-x + z - 173893/1000000))
    have s9:=mul_nonneg (show 0≤y - z + 1/2 by linarith) (sq_nonneg (-y + z - 36019/500000))
    have s10:=sq_nonneg (124455068322174526499608170802000000*a - 12230250000000000000000000000000000*x + 49899532271455602000000000000000000*y + 71487415583751893872517197398000000*z - 117261747443378441674425327896789057)
    have s11:=sq_nonneg (6922468992532150806057685009864084478971883944706020452016800000*x - 1711618810585519469173015723982776812618747622000000000000000000*y - 1122890249069035126439188009156923052697856722686225326026400000*z - 2429297780401093730232072704826615108379516156114070056785571603)
    have s12:=sq_nonneg (6591724807102988642135929579419575936637706952180672753944797630284843236906000000*y - 1827704869687635344277005896137277825689894456610516430918962050929965382010000000*z - 3615353177091905343160622968485324694948433833413068946751781191371024256837032557)
    have s13:=sq_nonneg (1215161436652190768205271835054890356324867972493984165005109465324202923941161868145337631712158348629108000000*z - 1043290692043545279220387802527743326530067646363071909058402308892611537878273534493920625955479644100726648397)
    simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]

theorem companionRightHub : inner15 mid15 highCut highCut (1/20000) := by
  unfold inner15
  rw [amountRightHub]
  norm_num [edge15,highCut,treeC,lineS,lineT,lineU,part,gain,charge,gap3]
#print axioms companionRightHub
#print axioms checkRightHub
end
end LimitPath
