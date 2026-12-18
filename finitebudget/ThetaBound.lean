import Tiling
import SideCost
import BridgeCost
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

def thetaCost (X Y L M R s : ℝ) :=
  selfCost X X+selfCost Y Y+outerPair X Y s+outerPair Y X s+
  selfCost L s+selfCost M s+selfCost R s+
  crossCost L M s+crossCost L R s+crossCost M L s+crossCost M R s+
  crossCost R L s+crossCost R M s+
  2*(flange X L s+flange X M s+flange X R s+flange Y L s+flange Y M s+flange Y R s)

theorem Net.theta (n : Net m) (o : Ordered4 a b c d) (u : m a c≤0) (v : m b d≤0)
    (hs : 0≤s) (l : s≤b-a) (k : s≤c-b) (r : s≤d-c) (w : m a b≤s) :
    area m ≤ thetaCost a (1-d) (b-a) (c-b) (d-c) s := by
  rw [n.area_cut o]
  obtain ⟨ha,ab,bc,cd,hd⟩:=o
  have e : m c a≤0:=(n.ps.sym _ _).trans_le u
  have t : m d b≤0:=(n.ps.sym _ _).trans_le v
  have w2 : m b c≤s:=by linarith only [n.ps.tri b a c,n.ps.sym b a,w,u]
  have w3 : m c d≤s:=by linarith only [n.ps.tri c b d,n.ps.sym c b,w2,v]
  have w4 : m a d≤s:=by linarith only [n.ps.tri a b d,w,v]
  have w5 : m d a≤s:=(n.ps.sym _ _).trans_le w4
  have h0 : a-0≤1:=by linarith
  have h1 : b-a≤1:=by linarith
  have h2 : c-b≤1:=by linarith
  have h3 : d-c≤1:=by linarith
  have h4 : 1-d≤1:=by linarith
  have j : endsAt 0 a a:=Or.inr rfl
  have z : endsAt d 1 d:=Or.inl rfl
  have aa:=(n.ps.zero a).le
  have bb:=(n.ps.zero b).le
  have cc:=(n.ps.zero c).le
  have dd:=(n.ps.zero d).le
  have a1 : meets m a b a:=Or.inl aa
  have a2 : meets m b c a:=Or.inr u
  have a3 : meets m c d a:=Or.inl u
  have d1 : meets m a b d:=Or.inr t
  have d2 : meets m b c d:=Or.inl t
  have d3 : meets m c d d:=Or.inr dd
  have p0:=n.same (sub_nonneg.mpr ha) le_rfl h0 (n.asc ha)
  have p1:=n.same hs l h1 w
  have p2:=n.same hs k h2 w2
  have p3:=n.same hs r h3 w3
  have p4:=n.same (sub_nonneg.mpr hd) le_rfl h4 (n.asc hd)
  have p04:=n.tail_tail ha j hd z h4 w4
  have p40:=n.tail_tail hd z ha j h0 w5
  have p12:=n.parallel hs l w k h2 (Or.inr ⟨u,bb⟩)
  have p13:=n.parallel hs l w r h3 (Or.inl ⟨u,v⟩)
  have p21:=n.parallel hs k w2 l h1 (Or.inr ⟨bb,e⟩)
  have p23:=n.parallel hs k w2 r h3 (Or.inr ⟨v,cc⟩)
  have p31:=n.parallel hs r w3 l h1 (Or.inl ⟨e,t⟩)
  have p32:=n.parallel hs r w3 k h2 (Or.inr ⟨cc,t⟩)
  have p01:=n.tail_arm ha j a1 hs w l h1
  have p02:=n.tail_arm ha j a2 hs w2 k h2
  have p03:=n.tail_arm ha j a3 hs w3 r h3
  have p41:=n.tail_arm hd z d1 hs w l h1
  have p42:=n.tail_arm hd z d2 hs w2 k h2
  have p43:=n.tail_arm hd z d3 hs w3 r h3
  have p10:=n.arm_tail ha j h0 a1 hs w l
  have p20:=n.arm_tail ha j h0 a2 hs w2 k
  have p30:=n.arm_tail ha j h0 a3 hs w3 r
  have p14:=n.arm_tail hd z h4 d1 hs w l
  have p24:=n.arm_tail hd z h4 d2 hs w2 k
  have p34:=n.arm_tail hd z h4 d3 hs w3 r
  simp only [sub_zero] at p0 p04 p40 p01 p02 p03 p10 p20 p30
  unfold band15 thetaCost
  linarith only [p0,p01,p02,p03,p04,p10,p1,p12,p13,p14,p20,p21,p2,p23,p24,
    p30,p31,p32,p3,p34,p40,p41,p42,p43,p4]
#print axioms Net.theta
end
end LimitPath
