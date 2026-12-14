import LayoutBridge
import CompareBridge
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace PathLaw
open Shortcuts Shortcuts.Spectrum

theorem certified_crossing {n : ℕ} {p : ℝ} (hn : sizeCut≤n) (hp : Threshold n p) :
    ∃ e d g j : Chord n, valid e d=true ∧ valid g j=true ∧
    Initial n (profile e d) ∧ (profile g j).solo < (profile e d).solo ∧
    n*((profile e d).solo-(profile g j).solo)≤upperConstant*((profile g j).joint-(profile e d).joint) ∧
    0<p ∧ p<1 ∧ n*p≤(upperConstant:ℝ) ∧ line (profile e d) p=line (profile g j) p ∧
    ∀ x y : Chord n, valid x y=true → line (profile x y) p≤line (profile e d) p := by
  obtain ⟨pu,pv,_⟩ := real_transition hp
  obtain ⟨a,b,u,v,c,eq⟩ := hp
  obtain ⟨e,d,ed,rfl⟩ := c.attainA
  obtain ⟨g,j,gj,rfl⟩ := c.attainB
  have hi := cert_initial c
  have r := (rate_bounds hi hn c).2
  have h := c.positive
  have l := c.soloDiff;have k := c.jointDiff
  have pos : 0<(u:ℝ)+v := by exact_mod_cast (show 0<u+v by omega)
  refine ⟨e,d,g,j,ed,gj,hi,by omega,?_,pu,pv,?_,?_,?_⟩
  · rw [l,k,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left];exact r
  · rw [eq,←mul_div_assoc,div_le_iff₀ pos]
    have z : (n:ℝ)*u≤(upperConstant:ℝ)*v := by exact_mod_cast r
    linarith only [z,show 0≤(upperConstant:ℝ)*u by positivity]
  · unfold line;rw [l,k];push_cast
    linarith only [(eq_div_iff pos.ne').mp eq]
  · intro x y xy
    have r₀ := (c.envelope x y xy).2
    unfold score at r₀
    have r₁ : (v:ℝ)*(profile x y).solo+(u:ℝ)*(profile x y).joint ≤
        (v:ℝ)*(profile e d).solo+(u:ℝ)*(profile e d).joint := by exact_mod_cast r₀
    have de := (eq_div_iff pos.ne').mp eq
    apply le_of_mul_le_mul_left _ pos
    unfold line
    linarith only [r₁,congrArg (· * ((profile x y).solo:ℝ)) de,
      congrArg (· * ((profile x y).joint:ℝ)) de,
      congrArg (· * ((profile e d).solo:ℝ)) de,
      congrArg (· * ((profile e d).joint:ℝ)) de]

def ExactTop : Prop :=
  ∀ {n : ℕ} {t : ℝ} (f : Frame n t) {r : Branch}, r∈table →
    ∀ e d g j : Chord n, valid e d=true → valid g j=true →
    f.tag e d=r.init → f.tag g j=r.init → (profile e d).solo=(profile g j).solo

def Control (C : ℝ) : Prop :=
  ∀ {n : ℕ} {t : ℝ} (f : Frame n t) (e d g j : Chord n),
    valid e d=true → f.Near e → f.Near d → valid g j=true → f.Near g → f.Near j →
    ∀ {p : ℝ}, 0≤p → p≤1 → n*p≤(upperConstant:ℝ) →
    line (profile g j) p≤line (profile e d) p →
    proxy ((n:ℤ)%2) (f.tag e d) t (n*p) ≤ proxy ((n:ℤ)%2) (f.tag g j) t (n*p)+2*(C/n)

variable {C : ℝ}
theorem transfer_bound (ct : Control C) (top : ExactTop) {n : ℕ} {t p ε : ℝ} (f : Frame n t) (hp : Threshold n p)
    {r : Branch} (hr : r∈table) (par : r.parity=(n:ℤ)%2)
    (hl : L r+ε≤t) (hu : t<H r-ε) (he : 0<ε)
    (hd : 100*(C/n)<ε) :
    |(n:ℝ)*p-F r t|<ε := by
  have hn := f.big;unfold cutoff at hn
  have cut : sizeCut≤n := by omega
  obtain ⟨e,d,g,j,v,w,hi,lt,cross,pu,pv,cap,eq,win⟩ := certified_crossing cut hp
  obtain ⟨⟨q,hq⟩,_⟩ := choose_start n (Nat.le_trans (by decide : 4≤sizeCut) cut)
  obtain ⟨ne,nd⟩ := local_competitor q e d hq hi v cut (by simp)
  obtain ⟨ng,nj⟩ := local_competitor q g j hq hi w cut cross
  have ae := f.locate q e hq ne;have ad := f.locate q d hq nd
  have ag := f.locate q g hq ng;have aj := f.locate q j hq nj
  obtain ⟨⟨a,b,ab,na,nb,ka⟩,⟨x,y,xy,nx,ny,kx⟩⟩ := f.witnesses hr
  have first : line (profile a b) 0≤line (profile e d) 0 := by
    have h : (profile a b).solo≤(profile e d).solo := hi.top _ ⟨a,b,ab,rfl⟩
    simpa [line] using (show ((profile a b).solo:ℝ)≤(profile e d).solo by exact_mod_cast h)
  have h₀ := ct f e d a b v ae ad ab na nb (le_refl 0) zero_le_one (by simp) first
  have h₁ := ct f g j e d w ag aj v ae ad pu.le pv.le cap eq.le
  have h₂ := ct f e d x y v ae ad xy nx ny pu.le pv.le cap (win x y xy)
  rw [ka,←par] at h₀
  simp only [mul_zero,proxy,zero_mul,sub_zero] at h₀
  rw [←par] at h₁;rw [kx,←par] at h₂
  have ne' (i : f.tag e d=r.init) (u : f.tag g j=r.init) : False := by
    exact (Nat.ne_of_lt lt) (top f hr e d g j v w i u).symm
  exact (compare_keys hr hl hu he (by positivity) hd (f.tagged e d v) (f.tagged g j w)
    ne' h₀ h₁ h₂).2

open Filter Topology
theorem exists_threshold (n : ℕ) (hn : sizeCut≤n) : ∃ p, Threshold n p := by
  obtain ⟨a,b,u,v,_,c,_⟩ := uniform_first n hn
  exact ⟨(u:ℝ)/((u:ℝ)+v),a,b,u,v,c,rfl⟩

/-- Unique first switching probability, with zero extension on a finite prefix. -/
def probability (n : ℕ) : ℝ :=
  if h : sizeCut≤n then Classical.choose (exists_threshold n h) else 0

theorem correct (n : ℕ) (hn : sizeCut≤n) : Threshold n (probability n) := by
  rw [probability,dif_pos hn];exact Classical.choose_spec (exists_threshold n hn)

theorem row_ok {o : Bool} {r : Branch} (i : ℕ) (hr : r∈rows o) :
    r∈table ∧ r.parity=(size o i:ℤ)%2 := by
  have par : (size o i:ℤ)%2=(o.toNat:ℤ) := by
    have h : o.toNat<2 := by cases o <;> decide
    unfold size;omega
  rw [par]
  cases o
  · simp only [rows,Bool.false_eq_true,if_false,evenRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> exact ⟨by simp [table],rfl⟩
  · simp only [rows,if_true,oddRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> exact ⟨by simp [table],rfl⟩

def scaled (p : ℕ→ℝ) (o : Bool) (i : ℕ) := (size o i:ℝ)*p (size o i)
theorem transfer_tracks (ct : Control C) (top : ExactTop) {p : ℕ→ℝ} (hp : ∀ n, sizeCut≤n → Threshold n (p n)) (o : Bool) :
    Tracks (rows o) (shift o) (scaled p o) := by
  intro ε he
  obtain ⟨M,hM⟩ := exists_nat_gt (100*C/ε)
  filter_upwards [eventually_ge_atTop (cutoff+M)] with i hi
  intro r hr hl hu
  have a : cutoff≤size o i ∧ M≤size o i := by unfold size;omega
  have b := a.1
  have k : sizeCut≤size o i := by unfold cutoff at b;omega
  have q : 0<(size o i:ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le (by decide : 0<sizeCut) k)
  have small {x : ℝ} (hx : 0<x) (h : 100*C/x<(size o i:ℝ)) :
      100*(C/size o i)<x := by
    rw [←mul_div_assoc,div_lt_iff₀ q]
    linarith only [(div_lt_iff₀ hx).mp h]
  obtain ⟨f⟩ := makeFrame o i b
  obtain ⟨rt,rp⟩ := row_ok i hr
  exact transfer_bound ct top f (hp _ k) rt rp hl hu he
    (small he (hM.trans_le (by exact_mod_cast a.2)))

#print axioms transfer_tracks
end PathLaw
