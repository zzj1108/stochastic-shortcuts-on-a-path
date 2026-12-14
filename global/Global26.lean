import Hull26
import Diagram
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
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

theorem phase_diagram {p : ℝ} (l : 0<p) (u : p<1) (v : P) :
    optimal 26 v p ↔ diagram v (odds p) := diagram_p hull26 l u v

theorem witnessA : legal 26 (3,15) (3,22) (9,22) ∧ score 26 (3,15) (3,22) (9,22)=V8 := by
  have h : legal 26 (3,15) (3,22) (9,22) := by unfold legal ok;decide
  exact ⟨h,(packed_score (by decide : 26≤26) h.1 h.2.1 h.2.2.1).symm.trans (by decide +kernel)⟩
theorem witnessB : legal 26 (3,15) (3,22) (10,22) ∧ score 26 (3,15) (3,22) (10,22)=V9 := by
  have h : legal 26 (3,15) (3,22) (10,22) := by unfold legal ok;decide
  exact ⟨h,(packed_score (by decide : 26≤26) h.1 h.2.1 h.2.2.1).symm.trans (by decide +kernel)⟩

theorem windows {p : ℝ} (l : 0<p) (u : p<1) :
    (optimal 26 V8 p ↔ r7≤odds p ∧ odds p≤r8 ∧ (odds p≤lo ∨ hi≤odds p)) ∧
    (optimal 26 V9 p ↔ lo≤odds p ∧ odds p≤hi) := by
  rw [phase_diagram l u,phase_diagram l u]
  norm_num [diagram,V0,V1,V2,V3,V4,V5,V6,V7,V8,V9,V10,V11,V12,P.mk.injEq]

theorem transition : optimal 26 V8 (3/5) ∧ optimal 26 V9 (3/4) ∧
    ¬ optimal 26 V8 (3/4) ∧ optimal 26 V8 (12/13) ∧ ¬ optimal 26 V8 (19/20) := by
  have x := windows (p:=3/5) (by norm_num) (by norm_num)
  have y := windows (p:=3/4) (by norm_num) (by norm_num)
  have z := windows (p:=12/13) (by norm_num) (by norm_num)
  have w := windows (p:=19/20) (by norm_num) (by norm_num)
  rw [x.1,y.2,y.1,z.1,w.1]
  rw [show odds (3/5)=3/2 by norm_num [odds], show odds (3/4)=3 by norm_num [odds],
    show odds (12/13)=12 by norm_num [odds], show odds (19/20)=19 by norm_num [odds]]
  obtain ⟨_,_,_,_,_,_,_,a,b,_,_⟩ := brackets
  have m := middle
  have z' : r8<19 := by
    unfold r8
    unfold root
    norm_num
    have ds := Real.sq_sqrt (show (0:ℝ)≤1617 by norm_num)
    nlinarith only [ds]
  exact ⟨⟨a.2.le,by linarith only [b],Or.inl m.1.le⟩,⟨m.2.1.le,m.2.2.1.le⟩,
    fun h=>(not_or.mpr ⟨not_le.mpr m.2.1,not_le.mpr m.2.2.1⟩) h.2.2,
    ⟨by linarith only [a],b.1.le,Or.inr m.2.2.2.le⟩,fun h=>not_le.mpr z' h.2.1⟩

theorem global_return : returns 26 := by
  obtain ⟨a,_,b,c,_⟩ := transition
  exact ⟨V8,3/5,3/4,12/13,by norm_num,by norm_num,by norm_num,by norm_num,a,b,c⟩

theorem only_pair : ∀ a∈H26, ∀ b∈H26, b.s<a.s → b.u<a.u → a=V8 ∧ b=V9 := by
  decide +kernel

theorem unique_return {a : P} {p q r : ℝ} (hp : 0<p) (h : p<q) (k : q<r) (hr : r<1)
    (lp : optimal 26 a p) (mq : ¬ optimal 26 a q) (rr : optimal 26 a r) :
    a=V8 ∧ lo<odds q ∧ odds q<hi ∧ odds p≤lo ∧ hi≤odds r := by
  have qp := hp.trans h
  have qr := k.trans hr
  have pp := h.trans qr
  rw [optimal_iff hp pp] at lp
  rw [optimal_iff qp qr,hull26.iff_top (positive_odds qp qr)] at mq
  rw [optimal_iff (qp.trans k) hr] at rr
  have ma := ((hull26.iff_top (positive_odds hp pp)).mp lp).1
  have bad : ¬ ∀ b∈H26, val b (odds q)≤val a (odds q) := fun s => mq ⟨ma,s⟩
  push_neg at bad
  obtain ⟨b,mb,m⟩ := bad
  have l := lp.2 b (hull26.real _ mb)
  have t := rr.2 b (hull26.real _ mb)
  have co := coefficients (c:=(a.s:ℝ)-b.s) (d:=(a.t:ℝ)-b.t) (e:=(a.u:ℝ)-b.u)
    (positive_odds hp pp) (rising h qr) (rising k hr)
    (by unfold val at l;linarith only [l]) (by unfold val at m;linarith only [m])
    (by unfold val at t;linarith only [t])
  have hs : b.s<a.s := by exact_mod_cast (sub_pos.mp co.1)
  have hu : b.u<a.u := by exact_mod_cast (sub_pos.mp co.2)
  obtain ⟨rfl,rfl⟩ := only_pair a ma b mb hs hu
  have notWin := mt (crossing (odds q)).1.mpr (not_le.mpr m)
  have both := not_or.mp notWin
  have ml := lt_of_not_ge both.1
  have mr := lt_of_not_ge both.2
  exact ⟨rfl,ml,mr,((crossing _).1.mp l).resolve_right (not_le.mpr ((rising h qr).trans mr)),
    ((crossing _).1.mp t).resolve_left (not_le.mpr (ml.trans (rising k hr)))⟩

theorem no_second_return {a : P} {p q r s t : ℝ}
    (h : 0<p) (i : p<q) (j : q<r) (k : r<s) (l : s<t) (m : t<1)
    (u : optimal 26 a p) (v : ¬optimal 26 a q) (w : optimal 26 a r)
    (z : ¬optimal 26 a s) (o : optimal 26 a t) : False := by
  have one := unique_return h i j (k.trans (l.trans m)) u v w
  have two := unique_return (h.trans (i.trans j)) k l m w z o
  exact not_le.mpr (middle.2.1.trans middle.2.2.1) (one.2.2.2.2.trans two.2.2.2.1)

#print axioms by_states
#print axioms phase_diagram
#print axioms witnessA
#print axioms witnessB
#print axioms windows
#print axioms transition
#print axioms global_return
#print axioms unique_return
#print axioms no_second_return
end
end Packed
