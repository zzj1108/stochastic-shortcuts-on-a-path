import Control
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Packed
noncomputable section
theorem by_states (n : Nat) (e f g : Edge) (p : ℝ) :
    expected (score n e f g) p =
      p*(1-p)^2*saving n (table n [e]) +
      p*(1-p)^2*saving n (table n [f]) +
      p*(1-p)^2*saving n (table n [g]) +
      p^2*(1-p)*saving n (table n [f,e]) +
      p^2*(1-p)*saving n (table n [g,e]) +
      p^2*(1-p)*saving n (table n [g,f]) +
      p^3*saving n (table n [g,f,e]) := by
  simp only [expected,score,table,Nat.cast_add];ring

def enter := (33-Real.sqrt 553)/4
def leave := (Real.sqrt 4017-27)/6

theorem endpoints : 9/4 < enter ∧ enter < 5/2 ∧ 6 < leave ∧ leave < 25/4 ∧
    -134+66*enter-4*enter^2=0 ∧ 274-27*leave-3*leave^2=0 := by
  have a := Real.sq_sqrt (by norm_num : (0:ℝ)≤553)
  have b := Real.sq_sqrt (by norm_num : (0:ℝ)≤4017)
  have c := Real.sqrt_nonneg 553
  have d := Real.sqrt_nonneg 4017
  unfold enter leave
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem differences (x : ℝ) :
    val core x-val west x = (x-enter)*(66-4*(x+enter)) ∧
    val core x-val east x = (leave-x)*(27+3*(x+leave)) ∧
    val core x-val shift x = 3*(2*x-9)*(x-5) := by
  obtain ⟨_,_,_,_,a,b⟩ := endpoints
  norm_num [val,core,west,east,shift]
  constructor
  · linarith
  constructor
  · linarith
  · ring

theorem middle (x : ℝ) :
    (val shift x ≤ val core x ↔ x≤9/2 ∨ 5≤x) ∧
    (val core x ≤ val shift x ↔ 9/2≤x ∧ x≤5) := by
  have eq := (differences x).2.2
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    by_contra! k
    linarith [mul_neg_of_pos_of_neg (show 0 < 3*(2*x-9) by linarith [k.1])
      (show x-5<0 by linarith [k.2])]
  · rintro (h|h)
    · linarith [mul_nonneg_of_nonpos_of_nonpos (show 3*(2*x-9)≤0 by linarith)
        (show x-5≤0 by linarith)]
    · linarith [mul_nonneg (show 0≤3*(2*x-9) by linarith) (show 0≤x-5 by linarith)]
  · intro h
    constructor
    · by_contra! k
      linarith [mul_pos_of_neg_of_neg (show 3*(2*x-9)<0 by linarith) (show x-5<0 by linarith)]
    · by_contra! k
      linarith [mul_pos (show 0<3*(2*x-9) by linarith) (show 0<x-5 by linarith)]
  · rintro ⟨h,k⟩
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤3*(2*x-9) by linarith)
      (show x-5≤0 by linarith)]

theorem outer {x : ℝ} (hx : 0<x) :
    (val west x ≤ val core x ∧ val east x ≤ val core x) ↔ enter≤x ∧ x≤leave := by
  obtain ⟨a,b,c,d,_,_⟩ := endpoints
  obtain ⟨u,v,_⟩ := differences x
  have h : 0<27+3*(x+leave) := by linarith
  rw [← sub_nonneg (a:=val core x) (b:=val west x),← sub_nonneg (a:=val core x) (b:=val east x),u,v,mul_nonneg_iff_of_pos_right h,sub_nonneg]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (by linarith : 0<66-4*(x+enter))).mp p),q⟩
  · rintro ⟨p,q⟩
    exact ⟨mul_nonneg (sub_nonneg.mpr p) (by linarith),q⟩

theorem compare_all {x : ℝ} (q : enter≤x ∧ x≤leave) {v : P} (h : feasible v) :
    val v x ≤ val core x ∨ v=shift := by
  obtain ⟨a,b,c,d,_,_⟩ := endpoints
  have z := (outer (by linarith [q.1] : 0<x)).mpr q
  rcases envelope h (a.le.trans q.1) (q.2.trans d.le) with r|r
  · exact Or.inl r.le
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl
  · exact Or.inl z.1
  · exact Or.inl le_rfl
  · exact Or.inr rfl
  · exact Or.inl z.2

theorem windows_x {x : ℝ} (hx : 0<x) :
    (top core x ↔ enter≤x ∧ x≤leave ∧ (x≤9/2 ∨ 5≤x)) ∧
    (top shift x ↔ 9/2≤x ∧ x≤5) := by
  obtain ⟨a,b,c,d,_,_⟩ := endpoints
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨_,h⟩
    have y := (outer hx).mp ⟨h _ west_ok,h _ east_ok⟩
    exact ⟨y.1,y.2,(middle x).1.mp (h _ shift_ok)⟩
  · rintro ⟨r,s,t⟩
    refine ⟨core_ok,fun v h=>?_⟩
    rcases compare_all ⟨r,s⟩ h with k|rfl
    · exact k
    · exact (middle x).1.mpr t
  · exact fun h=>(middle x).2.mp (h.2 _ core_ok)
  · intro z
    refine ⟨shift_ok,fun v h=>?_⟩
    rcases compare_all (x:=x) ⟨by linarith [z.1],by linarith [z.2]⟩ h with k|rfl
    · exact k.trans ((middle x).2.mpr z)
    · exact le_rfl

theorem windows {p : ℝ} (h : 0<p) (k : p<1) :
    (optimal core p ↔ enter≤odds p ∧ odds p≤leave ∧ (p≤9/11 ∨ 5/6≤p)) ∧
    (optimal shift p ↔ 9/11≤p ∧ p≤5/6) := by
  have a : (0:ℝ)<1-p := by linarith
  rw [optimal_iff h k,optimal_iff h k,(windows_x (positive_odds h k)).1,
    (windows_x (positive_odds h k)).2]
  have l : (odds p ≤ 9/2 ↔ p≤9/11) := by unfold odds;rw [div_le_iff₀ a];constructor <;> intro <;> linarith
  have r : (5 ≤ odds p ↔ 5/6≤p) := by unfold odds;rw [le_div_iff₀ a];constructor <;> intro <;> linarith
  have i : (9/2 ≤ odds p ↔ 9/11≤p) := by unfold odds;rw [le_div_iff₀ a];constructor <;> intro <;> linarith
  have j : (odds p ≤ 5 ↔ p≤5/6) := by unfold odds;rw [div_le_iff₀ a];constructor <;> intro <;> linarith
  rw [l,r,i,j];simp

theorem transition : optimal core (4/5) ∧ optimal shift (19/23) ∧ ¬ optimal core (19/23) ∧
    optimal core (17/20) ∧ ¬ optimal core (7/8) := by
  obtain ⟨a,b,c,d,_,_⟩ := endpoints
  simp only [(windows (by norm_num : (0:ℝ)<4/5) (by norm_num)).1,
    (windows (by norm_num : (0:ℝ)<19/23) (by norm_num)).1,
    (windows (by norm_num : (0:ℝ)<19/23) (by norm_num)).2,
    (windows (by norm_num : (0:ℝ)<17/20) (by norm_num)).1,
    (windows (by norm_num : (0:ℝ)<7/8) (by norm_num)).1]
  norm_num [odds]
  repeat' first | constructor | (intro _) | linarith

#print axioms by_states
#print axioms windows
#print axioms transition
end
end Packed
