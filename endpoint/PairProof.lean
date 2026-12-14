import BaseProof
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace PathLaw
open Shortcuts
theorem swapProfile {n : ℕ} (e d : Chord n) : profile e d=profile d e := by
  have a := joint_swap e d
  have b : (profile e d).solo=(profile d e).solo := by rw [singles,singles,add_comm]
  cases hx : profile e d; cases hy : profile d e
  rw [hx,hy] at a b; simp only [Profile.mk.injEq]; exact ⟨b,a⟩
namespace Frame
variable {n : ℕ} {t : ℝ} (f : Frame n t)
structure Rep (z : Key) (P : Profile) : Prop where
  att : Feasible n P
  matchPair : ∀ e d : Chord n, valid e d=true → f.tag e d=z → profile e d=P

theorem identify {e d : Chord n} (a : legalSingle e) (b : legalSingle d)
    (hi : f.idx e=f.idx d) (hu : imbalance e=imbalance d) : e=d := by
  have q := (f.basic e a).2.2
  have r := (f.basic d b).2.2
  rw [hi] at q
  have he := e.2.isLt;have hd := d.2.isLt
  unfold span at q r; unfold imbalance tailR at hu;unfold legalSingle at a b
  apply Prod.ext <;> apply Fin.ext <;> omega

private theorem classify {e d : Chord n} (v : valid e d=true) (ord : f.idx e≤f.idx d) :
    (f.tag e d=qe → f.idx e=0 ∧ imbalance e=0 ∧ f.idx d=1 ∧
      (imbalance d= -1 ∨ imbalance d=1)) ∧
    (f.tag e d=ee → f.idx e=1 ∧ f.idx d=1 ∧
      ((imbalance e= -1 ∧ imbalance d=1) ∨ (imbalance e=1 ∧ imbalance d= -1))) ∧
    (f.tag e d=qr → f.idx e=0 ∧ f.idx d=2 ∧ imbalance e=0 ∧ imbalance d=0) := by
  obtain ⟨p,q,_⟩ := (valid_iff ..).mp v
  have a := (f.basic e p).1
  have b := (f.basic d q).1
  simp only [tag,key,qe,ee,qr,Key.mk.injEq,abs_eq_max_neg]
  omega

private theorem build {z : Key} {P : Profile} (h : Feasible n P)
    (g : ∀ e d : Chord n, valid e d=true → f.idx e≤f.idx d → f.tag e d=z → profile e d=P) :
    f.Rep z P := by
  refine ⟨h,fun e d v tag' => ?_⟩
  rcases le_total (f.idx e) (f.idx d) with a|a
  · exact g e d v a tag'
  · rw [swapProfile]
    obtain ⟨x,y,h'⟩ := (valid_iff ..).mp v
    refine g d e ((valid_iff ..).mpr ⟨y,x,Ne.symm h'⟩) a ?_
    rw [←tag'];unfold tag key
    rw [abs_sub_comm (f.idx d),abs_sub_comm (imbalance d),add_comm (f.idx d),add_comm (imbalance d)]

theorem allRep (q u v r : Chord n)
    (lq : legalSingle q) (lu : legalSingle u) (lv : legalSingle v) (lr : legalSingle r)
    (iq : f.idx q=0) (iu : f.idx u=1) (iv : f.idx v=1) (ir : f.idx r=2)
    (xq : imbalance q=0) (xu : imbalance u= -1) (xv : imbalance v=1) (xr : imbalance r=0)
    (reflect : profile q v=profile q u) :
    f.Rep qe (profile q u) ∧ f.Rep ee (profile u v) ∧ f.Rep qr (profile q r) := by
  have ne₁ : q≠u := by intro h; rw [h] at iq;omega
  have ne₂ : u≠v := by intro h; rw [h] at xu;omega
  have ne₃ : q≠r := by intro h; rw [h] at iq;omega
  refine ⟨f.build ⟨q,u,(valid_iff ..).mpr ⟨lq,lu,ne₁⟩,rfl⟩ ?_,
    f.build ⟨u,v,(valid_iff ..).mpr ⟨lu,lv,ne₂⟩,rfl⟩ ?_,
    f.build ⟨q,r,(valid_iff ..).mpr ⟨lq,lr,ne₃⟩,rfl⟩ ?_⟩
  · intro e d val o k
    obtain ⟨a,b,_⟩ := (valid_iff ..).mp val
    obtain ⟨i,x,j,y⟩ := (f.classify val o).1 k
    rw [f.identify a lq (i.trans iq.symm) (x.trans xq.symm)]
    rcases y with y|y
    · rw [f.identify b lu (j.trans iu.symm) (y.trans xu.symm)]
    · rw [f.identify b lv (j.trans iv.symm) (y.trans xv.symm),reflect]
  · intro e d val o k
    obtain ⟨a,b,_⟩ := (valid_iff ..).mp val
    obtain ⟨i,j,⟨x,y⟩|⟨x,y⟩⟩ := (f.classify val o).2.1 k
    · rw [f.identify a lu (i.trans iu.symm) (x.trans xu.symm),
        f.identify b lv (j.trans iv.symm) (y.trans xv.symm)]
    · rw [f.identify a lv (i.trans iv.symm) (x.trans xv.symm),
        f.identify b lu (j.trans iu.symm) (y.trans xu.symm),swapProfile]
  · intro e d val o k
    obtain ⟨a,b,_⟩ := (valid_iff ..).mp val
    obtain ⟨i,j,x,y⟩ := (f.classify val o).2.2 k
    rw [f.identify a lq (i.trans iq.symm) (x.trans xq.symm),
        f.identify b lr (j.trans ir.symm) (y.trans xr.symm)]
end Frame
end PathLaw
