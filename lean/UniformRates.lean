import Envelope
import Translation
set_option autoImplicit false
namespace Shortcuts

private theorem gainPerturb {n : Nat} (q e f : Chord n) :
    (profile e f).joint≤chordGain q+n*(n*(2*moveCost e q+moveCost f q)) ∧
    chordGain q≤(profile e f).joint+n*(n*moveCost e q) := by
  have h := totalStability e f q
  dsimp only at h
  change _-total (bothDist e f)≤(_-total (relax pathDist q.1 q.2))+_ ∧
    _-total (relax pathDist q.1 q.2)≤(_-total (bothDist e f))+_
  change total (relax pathDist q.1 q.2)≤total (bothDist e f)+_ ∧
    total (bothDist e f)≤total (relax pathDist q.1 q.2)+_ at h
  omega

theorem leftRoom {n : Nat} (q : Chord n) (hq : bestSingle q) (h : Nat) (hn : 1024*(h+1)≤n) :
    h≤q.1.val := by
  have b := best_balanced q hq
  have i := (best_interior q hq (by omega)).2
  have legal := hq.1; have hi := q.2.isLt
  unfold legalSingle at legal
  change -1≤(q.1.val : Int)-(tailR q : Int) ∧ (q.1.val : Int)-(tailR q : Int)≤1 at b
  unfold tailR at b
  unfold span at i
  omega

private theorem soloFloor {n : Nat} (q : Chord n) (hq : bestSingle q) {a : Profile} (ha : Initial n a)
    (hn : 2048≤n) : 2*chordGain q≤a.solo+2*n := by
  have room := leftRoom q hq 1 hn
  have v := shift_legal q hq.1 1 (by decide) room
  have t := ha.top _ ⟨q,leftShift q 1,v,rfl⟩
  have h := shift_loss q hq 1 room
  rw [singles] at t
  omega

private theorem transportBound {n : Nat} (q : Chord n) (hq : bestSingle q) {a : Profile} (ha : Initial n a)
    (hn : 2048≤n) (e f : Chord n) (leg : valid e f=true) :
    n*(2*moveCost e q+moveCost f q)≤4000*(a.solo-(profile e f).solo)+16000*n := by
  have s := soloFloor q hq ha hn
  have ⟨he,hf,_⟩ := (valid_iff ..).mp leg
  have p := ha.top _ ⟨e,f,leg,rfl⟩
  rw [singles] at p ⊢
  have x := uniform_edge_location q e hq he (by omega)
  have y := uniform_edge_location q f hq hf (by omega)
  have xe := hq.2 e he;have yf := hq.2 f hf
  rw [Nat.mul_add,show n*(2*moveCost e q)=2*(n*moveCost e q) by ac_rfl]
  omega

theorem initial_proximity {n : Nat} (q : Chord n) (hq : bestSingle q) {a : Profile} (ha : Initial n a)
    (hn : 2048≤n) :
    a.joint≤chordGain q+16000*(n*n) ∧ chordGain q≤a.joint+16000*(n*n) := by
  obtain ⟨e,f,v,eq⟩ := ha.attained
  have d := transportBound q hq ha hn e f v
  rw [eq,Nat.sub_self] at d
  have low : n*moveCost e q≤n*(2*moveCost e q+moveCost f q) := Nat.mul_le_mul_left _ (by omega)
  have dp : n*(2*moveCost e q+moveCost f q)≤16000*n := by omega
  have h := gainPerturb q e f
  rw [eq] at h
  have h1 := Nat.mul_le_mul_left n dp
  have h2 := Nat.mul_le_mul_left n (Nat.le_trans low dp)
  rw [show n*(16000*n)=16000*(n*n) by ac_rfl] at h1 h2
  omega

theorem uniform_stable {n : Nat} {a : Profile} (ha : Initial n a) (hn : 2048≤n)
    (e f : Chord n) (leg : valid e f=true) :
    score (profile e f) 1 (36000*(n*n))≤score a 1 (36000*(n*n)) := by
  obtain ⟨⟨q,hq⟩,_⟩ := choose_start n (by omega)
  let z := profile e f
  let L := a.solo-z.solo
  have s := ha.top z ⟨e,f,leg,rfl⟩
  by_cases eq : z.solo=a.solo
  · exact boundScore _ _ _ _ s (ha.tie z ⟨e,f,leg,rfl⟩ eq)
  by_cases j : z.joint≤a.joint
  · exact boundScore _ _ _ _ s j
  have pl : 1≤L := by dsimp [L];omega
  have h := (gainPerturb q e f).1
  have b := (initial_proximity q hq ha hn).2
  have t := Nat.mul_le_mul_left n (transportBound q hq ha hn e f leg)
  change n*(n*_)≤n*(4000*L+16000*n) at t
  rw [Nat.mul_add n (4000*L) (16000*n),show n*(16000*n)=16000*(n*n) by ac_rfl,
    show n*(4000*L)=4000*(n*L) by ac_rfl] at t
  have nn : n≤n*n := by simpa using Nat.mul_le_mul_left n (by omega : 1≤n)
  have grow := Nat.mul_le_mul_right L nn
  have base : n*n≤(n*n)*L := by simpa using Nat.mul_le_mul_left (n*n) pl
  change z.joint≤chordGain q+_ at h
  apply (crossover a z L (z.joint-a.joint) 1 _ (by dsimp [L];omega) (by omega)).2.mpr
  rw [show 36000*(n*n)*L=36000*((n*n)*L) by ac_rfl]
  omega

def slideSize : Nat := 20480000
def upperConstant := slideSize*(slideSize+1)+1
def sizeCut := 1024*(slideSize+1)

theorem uniform_spoiler {n : Nat} {a : Profile} (ha : Initial n a) (hn : sizeCut≤n) :
    ∃ z, Feasible n z ∧ a.joint<z.joint ∧ score a upperConstant n<score z upperConstant n := by
  have small : 2048≤n := Nat.le_trans (by decide : 2048≤sizeCut) hn
  obtain ⟨⟨q,hq⟩,_⟩ := choose_start n (by omega)
  let e := leftShift q slideSize
  let z := profile q e
  have room := leftRoom q hq slideSize hn
  have v := shift_legal q hq.1 slideSize (by decide) room
  have fz : Feasible n z := ⟨q,e,v,rfl⟩
  have s := ha.top z fz
  have b := (initial_proximity q hq ha small).1
  have gain := shift_bonus q hq slideSize hn
  change (n*n)*20480000≤1024*(z.joint-chordGain q) at gain
  have diff : n*n≤z.joint-a.joint := by omega
  have pos : 0<n*n := Nat.mul_pos (by omega) (by omega)
  have hj : a.joint<z.joint := by omega
  let C := slideSize*(slideSize+1)
  have lost := shift_loss q hq slideSize room
  change chordGain q ≤ chordGain e + n*C at lost
  obtain ⟨i,j,vv,p⟩ := ha.attained
  have ⟨vi,vj,_⟩ := (valid_iff ..).mp vv
  have iM := hq.2 i vi;have jM := hq.2 j vj
  have cap : a.solo≤2*chordGain q := by rw [←p,singles];omega
  have zs : z.solo=chordGain q+chordGain e := rfl
  have loss : a.solo-z.solo≤n*C := by omega
  have gg := Nat.mul_le_mul_left (C+1) diff
  have ll := Nat.mul_le_mul_left n loss
  rw [show n*(n*C)=C*(n*n) by ac_rfl] at ll
  rw [Nat.add_mul, Nat.one_mul] at gg
  have win : n*(a.solo-z.solo)<upperConstant*(z.joint-a.joint) := by
    change _<(C+1)*_;omega
  refine ⟨z,fz,hj,?_⟩
  have cr := (crossover a z (a.solo-z.solo) (z.joint-a.joint) upperConstant n (by omega) (by omega)).2
  omega

theorem rate_bounds {n : Nat} {a b : Profile} {L H : Nat} (ha : Initial n a) (hn : sizeCut≤n)
    (c : FirstCertificate n a b L H) :
    H≤(36000*(n*n))*L ∧ n*L≤upperConstant*H := by
  have small := Nat.le_trans (by decide : 2048≤sizeCut) hn
  constructor
  · obtain ⟨e,f,v,rfl⟩ := c.attainB
    have s := uniform_stable ha small e f v
    have bad := c.after 1 (36000*(n*n))
    omega
  · obtain ⟨z,⟨e,f,v,rfl⟩,_,win⟩ := uniform_spoiler ha hn
    have good := c.before e f v upperConstant n
    omega

theorem uniform_first (n : Nat) (hn : sizeCut≤n) :
    ∃ a b L H, Initial n a ∧ FirstCertificate n a b L H ∧
      H≤(36000*(n*n))*L ∧ n*L≤upperConstant*H := by
  obtain ⟨_,a,ha⟩ := choose_start n (Nat.le_trans (by decide : 4≤sizeCut) hn)
  obtain ⟨z,pz,j,_⟩ := uniform_spoiler ha hn
  obtain ⟨b,L,H,c⟩ := first_exists ha ⟨z,pz,j⟩
  exact ⟨a,b,L,H,ha,c,rate_bounds ha hn c⟩

#print axioms uniform_first
end Shortcuts

