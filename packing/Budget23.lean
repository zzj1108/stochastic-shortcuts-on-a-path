import Mirror23
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}

def Test23 (v : Trio) := v∈box 3 ∧ S v≤6203/10^4 ∧ T v≤4629/10^4 ∧ U v≤1135/10^4

theorem triangle23 (hp : 0<p) (hq : p≤1) (w : Test23 v)
    (s : 67014/10^5≤S u) (g : 14155/10^5≤U u) : Better23 u p := by
  obtain ⟨h,i,j,k⟩:=w
  refine ⟨v,h,compare23 hp hq (a:=4984/10^5) (b:=-3825/10^5) (c:=2805/10^5)
    (by linarith only [s,i]) (by linarith only [g,j,total23 u]) (by linarith only [g,k]) ?_⟩
  linarith only [sq_nonneg (1-p-2/5*p),sq_nonneg (1-p),sq_nonneg p,
    mul_nonneg hp.le (sub_nonneg.mpr hq)]

theorem twin_trial23 (e : area base=1/3) (hp : 0<p) (hq : p≤1) (w : Test23 v)
    (l : 0≤a) (m : a≤x) (n : x≤1) (k : a≤y) (r : y≤1) :
    Better23 (triple a x x y) p := by
  by_cases b : S (triple a x x y)<62772/10^5 ∧ p≤1/2
  · exact twin_gap23 e hp b.2 l m n k r b.1
  obtain ⟨h,i,j,d⟩:=w
  obtain ⟨s0,t0,u0⟩:=twin_states23 e l m n k r
  have f : 14155/10^5≤H23 a x y := by
    have t : low17≤H23 a x y:=three17 (b:=min x y) l (max_le n r) (m.trans (le_max_left _ _))
    linarith only [t,low_num17]
  have q : 19526/10^5≤J23 a x:=(one_num17 e (show valid (a,x) from ⟨l,m,n⟩)).trans_eq (single17 e (show valid (a,x) from ⟨l,m,n⟩))
  have g : 19526/10^5≤J23 a y:=(one_num17 e (show valid (a,y) from ⟨l,k,r⟩)).trans_eq (single17 e (show valid (a,y) from ⟨l,k,r⟩))
  have t1 : 1546/10^5≤T (triple a x x y)-T v := by linarith only [t0,q,f,j]
  have u1 : 2805/10^5≤U (triple a x x y)-U v := by linarith only [u0,f,d]
  have z:=mul_nonneg hp.le (sub_nonneg.mpr hq)
  rcases le_total p (1/2) with c|c
  · have s : 62772/10^5≤S (triple a x x y):=le_of_not_gt (fun m'=>b ⟨m',c⟩)
    refine ⟨v,h,compare23 hp hq (a:=0) (by linarith only [s,i]) t1 u1 ?_⟩
    linarith only [z,sq_nonneg p]
  · refine ⟨v,h,compare23 hp hq (a:=-3452/10^5) (by linarith only [s0,q,g,i]) t1 u1 ?_⟩
    linarith only [mul_nonneg (show 0≤p-(1-p) by linarith) (sub_nonneg.mpr hq),
      mul_nonneg hp.le (show 0≤p-(1-p) by linarith),sq_nonneg p]

theorem three_loss23 (e : area base=1/3) (hp : 0<p) (hq : p≤1) (w : Test23 v)
    (h : u∈box 3) (g : Three23 u) : Better23 u p := by
  rcases classify23 e h g with s|⟨a,x,y,l,m,n,k,r,f⟩
  · exact triangle23 hp hq w s (floor23 e g)
  · unfold Better23
    rw [← f p]
    exact twin_trial23 e hp hq w l m n k r

def Early23 (v : Trio) := v∈box 3 ∧ S v≤59914/10^5 ∧ T v≤49181/10^5 ∧ U v≤13181/10^5

theorem high_S23 (hp : 0<p) (l : p≤1/12) (w : Early23 v)
    (s : 60675/10^5≤S u) (g : 1415/10^4≤U u) : Better23 u p := by
  obtain ⟨h,i,j,k⟩:=w
  refine ⟨v,h,compare23 hp (by linarith) (a:=761/10^5) (b:=-6731/10^5) (c:=969/10^5)
    (by linarith only [s,i]) (by linarith only [g,j,total23 u]) (by linarith only [g,k]) ?_⟩
  linarith only [mul_nonneg (show 0≤1-p by linarith) (show 0≤1-12*p by linarith),
    mul_nonneg hp.le (show 0≤1-p by linarith),sq_nonneg p]

#print axioms three_loss23
#print axioms high_S23
end
end LimitPath
