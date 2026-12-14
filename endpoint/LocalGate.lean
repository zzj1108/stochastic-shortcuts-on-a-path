import BridgeBase
import PairProof
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace PathLaw
open Shortcuts Shortcuts.Spectrum
def start (p : ℤ) := if p=0 then qe else qr
def finish (p : ℤ) := if p=0 then ee else qe

def tiny (n : ℕ) (p : ℝ) :=
  p≤1/4 ∧ (n:ℝ)*p*Cjoint≤1/4 ∧ (n:ℝ)*p*(3*(radius:ℝ)+16000)≤1/100000
def large (n : ℕ) := 10000*errS height≤(n:ℝ)

namespace Frame
variable {n : ℕ} {t : ℝ} (f : Frame n t)
theorem Jbound (e d : Chord n) (v : valid e d=true) (a : f.Near e) (b : f.Near d) :
    |4*((profile e d).joint:ℝ)-2*(profile e d).solo-coeff*(n:ℝ)^2*G (f.tag e d)|≤Cjoint*n := by
  let V := vol f.l f.m f.right e.1.val e.2.val d.1.val d.2.val
  let s := profile e d
  have e₀ : 4*s.joint≤2*s.solo+V+charge rad n ∧ 2*s.solo+V≤4*s.joint+charge rad n :=
    joint_estimate e.1 e.2 d.1 d.2 f.shape a.1 b.1 a.2 b.2 f.room.1
  have e₁ : 4*(s.joint:ℝ)≤2*s.solo+V+charge rad n ∧
      2*(s.solo:ℝ)+V≤4*s.joint+charge rad n := by exact_mod_cast e₀
  have e₂ : (charge rad n:ℝ)=bill*n := by unfold charge bill;push_cast;ring
  rw [e₂] at e₁
  obtain ⟨h,g,_⟩ := (valid_iff ..).mp v
  have e₃ : |(V:ℝ)-coeff*(n:ℝ)^2*G (f.tag e d)|≤volError*n := f.volume_bound e d h g a b
  change |4*(s.joint:ℝ)-2*s.solo-coeff*(n:ℝ)^2*G (f.tag e d)|≤Cjoint*n
  rw [abs_le] at e₃ ⊢
  unfold Cjoint
  constructor <;> linarith only [e₁.1,e₁.2,e₃.1,e₃.2]

theorem nearTop {a : Profile} (ha : Initial n a) (big : large n)
    (e d : Chord n) (v : valid e d=true) (x : f.Near e) (y : f.Near d)
    (loss' : (a.solo:ℝ)-(profile e d).solo≤(n:ℝ)/10000) :
    contender ((n:ℤ)%2) t (f.tag e d) := by
  have aux (z : Key) (h : f.has z) :
      U ((n:ℤ)%2) (f.tag e d) t ≤ U ((n:ℤ)%2) z t+1/100 := by
    obtain ⟨g,j,w,c,b,hz⟩ := h
    obtain ⟨u,_⟩ := f.profile_bound e d v x y
    obtain ⟨r,_⟩ := f.profile_bound g j w c b
    rw [hz,abs_le] at r;rw [abs_le] at u
    have m : ((profile g j).solo:ℝ)≤a.solo := by exact_mod_cast ha.top _ ⟨g,j,w,rfl⟩
    have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by have := f.form;omega)
    have rr := mul_lt_mul_of_pos_right rb.1 hn
    apply le_of_mul_le_mul_left _ (show 0<3*R*n by linarith)
    unfold large at big
    linarith only [u.2,r.1,m,loss',big,rr,hn]
  have aa := f.witnesses (r:=e1) (by simp [table])
  have bb := f.witnesses (r:=o1) (by simp [table])
  exact ⟨aux qe aa.1,aux ee aa.2,aux qr bb.1⟩

theorem cheapTop {a : Profile} (ha : Initial n a) (big : large n) (ht : 1/2≤t) :
    ∃ e d : Chord n, valid e d=true ∧ profile e d=a ∧
     (f.tag e d=start ((n:ℤ)%2) ∨ f.tag e d=finish ((n:ℤ)%2)) := by
  have cut : sizeCut≤n := by have := f.big; unfold cutoff at this;omega
  obtain ⟨e,d,v,w⟩ := ha.attained
  obtain ⟨⟨q,hq⟩,_⟩ := choose_start n (Nat.le_trans (by decide : 4≤sizeCut) cut)
  obtain ⟨ne,nd⟩ := local_competitor q e d hq ha v cut (by simp [w])
  have c := f.nearTop ha big e d v (f.locate q e hq ne) (f.locate q d hq nd)
    (by rw [w,sub_self]; positivity)
  refine ⟨e,d,v,w,?_⟩
  have l := keyGate (by omega) f.limits (f.tagged e d v) c
  unfold start finish
  rcases l with i|⟨_,h⟩|⟨h,i,_⟩|⟨h,i,_⟩
  · split <;> simp [i]
  · linarith
  · right;rw [if_pos h];exact i
  · left;rw [if_neg (by omega)];exact i

private theorem strictG {s u : Profile} {i j : Key} {p : ℝ}
    (pp : 0<p) (sm : tiny n p) (lt : u.solo<s.solo) (eq : line s p=line u p)
    (a : |4*(s.joint:ℝ)-2*s.solo-coeff*(n:ℝ)^2*G i|≤Cjoint*n)
    (b : |4*(u.joint:ℝ)-2*u.solo-coeff*(n:ℝ)^2*G j|≤Cjoint*n) :
    G i<G j := by
  have one : (u.solo:ℝ)+1≤s.solo := by exact_mod_cast lt
  by_contra! no
  have v := mul_le_mul_of_nonneg_left no
    (show 0≤coeff*(n:ℝ)^2 from mul_nonneg (by unfold coeff;linarith [rb.2]) (sq_nonneg _))
  have q : (u.joint:ℝ)-s.joint≤Cjoint*n/2 := by
    linarith only [(abs_le.mp a).1,(abs_le.mp b).2,one,v]
  unfold line at eq
  linarith only [eq,sm.1,sm.2.1,mul_le_mul_of_nonneg_left q pp.le,
    mul_le_mul_of_nonneg_left one (show 0≤1-p by linarith [sm.1])]

theorem orderKeys {i j : Key} {a : ℤ} (par : a=0 ∨ a=1)
    (oi : ok i) (oj : ok j) (ht : 0≤t ∧ t≤2)
    (ci : contender a t i) (cj : contender a t j) (lt : G i<G j) :
    i=start a ∧ j=finish a ∧ 1/2≤t := by
  have h := keyGate par ht oi ci
  have k := keyGate par ht oj cj
  rcases h with rfl|⟨rfl,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;>
    rcases k with rfl|⟨rfl,_⟩|⟨u,rfl,_⟩|⟨u,rfl,_⟩ <;>
    norm_num [qe,qf,ee,qr,G,start,finish] at lt ⊢ <;>
    first | contradiction | (simp_all only [if_pos,if_neg,zero_ne_one,one_ne_zero,true_and,and_self]; done) | linarith [rb.1]
theorem exchange {p : ℝ} {A B : Profile} (ha : f.Rep (start ((n:ℤ)%2)) A)
    (hb : f.Rep (finish ((n:ℤ)%2)) B) (hp : Threshold n p) (big : large n) (sm : tiny n p) :
    B.solo<A.solo ∧ line A p=line B p ∧ 1/2≤t := by
  have cut : sizeCut≤n := by have := f.big; unfold cutoff at this;omega
  obtain ⟨e,d,g,j,v,w,hi,lt,cross,pu,_,_,eq,_⟩ := certified_crossing cut hp
  obtain ⟨⟨q,hq⟩,_⟩ := choose_start n (Nat.le_trans (by decide : 4≤sizeCut) cut)
  obtain ⟨ne,nd⟩ := local_competitor q e d hq hi v cut (by simp)
  obtain ⟨ng,nj⟩ := local_competitor q g j hq hi w cut cross
  have ae := f.locate q e hq ne;have ad := f.locate q d hq nd
  have ag := f.locate q g hq ng;have aj := f.locate q j hq nj
  have strict := strictG pu sm lt eq (f.Jbound e d v ae ad) (f.Jbound g j w ag aj)
  have loss : ((profile e d).solo:ℝ)-(profile g j).solo≤(n:ℝ)/10000 := by
    have low := (initial_proximity q hq hi (Nat.le_trans (by decide : 2048≤sizeCut) cut)).2
    have ub : (profile g j).joint≤chordGain q+n*(n*(2*moveCost g q+moveCost j q)) := by
      have h := (totalStability g j q).1
      change total (relax pathDist q.1 q.2)≤total (bothDist g j)+_ at h
      change _-total (bothDist g j)≤(_-total (relax pathDist q.1 q.2))+_
      omega
    have h : (profile g j).joint≤(profile e d).joint+n*(n*(3*radius+16000)) := by
      have x := Nat.mul_le_mul_left n (Nat.mul_le_mul_left n
        (show 2*moveCost g q+moveCost j q≤3*radius by omega))
      rw [Nat.mul_add n (3*radius) 16000,Nat.mul_add n (n*(3*radius)) (n*16000),
        show n*(n*16000)=16000*(n*n) by ac_rfl]
      omega
    have hh : ((profile g j).joint:ℝ)≤(profile e d).joint+(n:ℝ)*(n*(3*(radius:ℝ)+16000)) :=
      by exact_mod_cast h
    have m : ((profile g j).solo:ℝ)≤(profile e d).solo := by exact_mod_cast lt.le
    unfold line at eq
    linarith only [eq,m,mul_le_mul_of_nonneg_left m (show 0≤1/4-p by linarith [sm.1]),
      mul_le_mul_of_nonneg_left hh pu.le, mul_le_mul_of_nonneg_right sm.2.2 (Nat.cast_nonneg n),
      Nat.cast_nonneg (α:=ℝ) n]
  have a := f.nearTop hi big e d v ae ad (by rw [sub_self];positivity)
  have b := f.nearTop hi big g j w ag aj loss
  obtain ⟨ka,kb,u⟩ := orderKeys (by omega) (f.tagged e d v) (f.tagged g j w) f.limits a b strict
  rw [←ha.matchPair e d v ka,←hb.matchPair g j w kb]
  exact ⟨lt,eq,u⟩

theorem reverseExchange {p r : ℝ} {A B : Profile} (ha : f.Rep (start ((n:ℤ)%2)) A)
    (hb : f.Rep (finish ((n:ℤ)%2)) B) (hp : Threshold n p) (big : large n)
    (phase' : 1/2≤t) (sm : tiny n r) (s : B.solo<A.solo) (tie : line A r=line B r)
    (win : ∀ x, r<x → line A x<line B x) : p=r := by
  obtain ⟨po,_,a,_,ia,_,opt,_,_⟩ := real_transition hp
  obtain ⟨e,d,v,eq,k⟩ := f.cheapTop ia big phase'
  have same : a=A := by
    rcases k with k|k
    · exact eq.symm.trans (ha.matchPair e d v k)
    · have h := ia.top _ ha.att
      rw [←eq,hb.matchPair e d v k] at h
      omega
  have up : p≤r := by
    have oi := opt B hb.att p po.le le_rfl
    rw [same] at oi
    exact le_of_not_gt (fun h => not_le.mpr (win p h) oi)
  have pc : tiny n p := by
    have h := mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α:=ℝ) n)
    exact ⟨up.trans sm.1,(mul_le_mul_of_nonneg_right h nonneg_constants.2.1).trans sm.2.1,
      (mul_le_mul_of_nonneg_right h (by positivity)).trans sm.2.2⟩
  have ep := (f.exchange ha hb hp big pc).2.1
  have diff (x : ℝ) : line A x-line B x =
      (A.solo:ℝ)-B.solo+x*((A.joint:ℝ)-B.joint-(A.solo-B.solo)) := by unfold line; ring
  have l : (A.solo:ℝ)≠B.solo := by exact_mod_cast (ne_of_gt s)
  have non : (A.joint:ℝ)-B.joint-(A.solo-B.solo)≠0 := by
    intro h
    have hh := diff p
    rw [h] at hh;apply l;linarith
  apply mul_right_cancel₀ non
  linarith only [diff p,diff r,ep,tie]

#print axioms exchange
#print axioms reverseExchange
end Frame
end PathLaw
