import Trials
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace LimitPath
noncomputable section

private theorem amountBridgeHub : early15.cost edge15 (9/50)+(0) = -70857453099428879632035015319770745446612926229/200000000000000000000000000000000000000000000000 := by
  norm_num [early15,edge15,Trial15.cost,skewC,shortT,thetaCost,selfCost,crossCost,flange,outerPair,
    tent,lineS,lineU,part,gain]

theorem checkBridgeHub : outer15 early15 edge15 (9/50) (0) := by
  rintro a x y z ⟨ha,hx,hy,hz,ht⟩
  rw [amountBridgeHub]
  rcases le_total x (1/2) with side|side
  · have s0:=mul_nonneg (show 0≤1/2 - a by linarith) (sq_nonneg (a - 203283/1000000))
    have s1:=mul_nonneg (show 0≤x by linarith) (sq_nonneg (708979/1000000 - x))
    have s2:=mul_nonneg (show 0≤y by linarith) (sq_nonneg (394763/500000 - y))
    have s3:=mul_nonneg (show 0≤z by linarith) (sq_nonneg (169847/200000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1/2 by linarith) (sq_nonneg (-a + x - 15803/31250))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 586243/1000000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 10093/15625))
    have s7:=mul_nonneg (show 0≤x - y + 1 by linarith) (sq_nonneg (-x + y - 80547/1000000))
    have s8:=mul_nonneg (show 0≤x - z + 1 by linarith) (sq_nonneg (-x + z - 4383/31250))
    have s9:=mul_nonneg (show 0≤y - z + 1 by linarith) (sq_nonneg (-y + z - 59709/1000000))
    have s10:=sq_nonneg (16496393443527015112800000*a - 1954432000000000000000000*x + 571428748288265156000000*y + 800854634487039605760000*z - 3099048804953431461142243)
    have s11:=sq_nonneg (217411765276766123772494773156588690940000000*x - 52449471125148758855928220702053859420000000*y - 32451930840946426306329059795154490982400000*z - 85170540136592522043284170450543568337319219)
    have s12:=sq_nonneg (190108855360548081709277639041147184481293854064557367980000000*y - 115563479984882838608179451896609599614115487735433795839200000*z - 51955067701532993921387887621907871406518965590169510834468617)
    have s13:=sq_nonneg (808332734870395748340013913833149064457585790633188066230172001803016920280800000*z - 686464990546720775377419506559794858505630999425851327605773378008796344001816297)
    simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]
  · have s0:=mul_nonneg (show 0≤1 - a by linarith) (sq_nonneg (a - 203283/1000000))
    have s1:=mul_nonneg (show 0≤x - 1/2 by linarith) (sq_nonneg (708979/1000000 - x))
    have s2:=mul_nonneg (show 0≤y - 1/2 by linarith) (sq_nonneg (394763/500000 - y))
    have s3:=mul_nonneg (show 0≤z - 1/2 by linarith) (sq_nonneg (169847/200000 - z))
    have s4:=mul_nonneg (show 0≤a - x + 1 by linarith) (sq_nonneg (-a + x - 15803/31250))
    have s5:=mul_nonneg (show 0≤a - y + 1 by linarith) (sq_nonneg (-a + y - 586243/1000000))
    have s6:=mul_nonneg (show 0≤a - z + 1 by linarith) (sq_nonneg (-a + z - 10093/15625))
    have s7:=mul_nonneg (show 0≤x - y + 1/2 by linarith) (sq_nonneg (-x + y - 80547/1000000))
    have s8:=mul_nonneg (show 0≤x - z + 1/2 by linarith) (sq_nonneg (-x + z - 4383/31250))
    have s9:=mul_nonneg (show 0≤y - z + 1/2 by linarith) (sq_nonneg (-y + z - 59709/1000000))
    have s10:=sq_nonneg (1087787915109095112800000*a + 45568000000000000000000*x + 571428748288265156000000*y + 800854634487039605760000*z - 1384699247320051429782243)
    have s11:=sq_nonneg (31441401291946826940872249647143690940000000*x - 6417273586583224096083548625400859420000000*y - 4948462394874241251589589079641530982400000*z - 13022270365947848873586295571101147490719219)
    have s12:=sq_nonneg (10738226310326638271132908073178732411121828571090874460000000*y - 2753279006925920997477269759039415470473433006874501218400000*z - 6139932757834061876219091184822329544427794772973364257224509)
    have s13:=sq_nonneg (181183885707470020845798289073454139304669397113448529227643954889563000021600000*z - 153867911394657895900063617605412851347130671295858069090077234637272348667135869)
    simp only [edge15,highCut,starC,Bool.false_eq_true,if_false,braidC,symS,symT,symU,
      lineS,lineU,pairSum,charge,part,gain]
    linarith only [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13]

theorem companionBridgeHub : inner15 early15 edge15 (9/50) (0) := by
  unfold inner15
  rw [amountBridgeHub]
  norm_num [edge15,highCut,treeC,lineS,lineT,lineU,part,gain,charge,gap3]
#print axioms companionBridgeHub
#print axioms checkBridgeHub
end
end LimitPath
