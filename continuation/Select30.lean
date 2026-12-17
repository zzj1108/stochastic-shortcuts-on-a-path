import Existence30
import Growth30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p a x y z : ℝ}

def Valid30 (p : ℝ) (v : Output4) :=
    Region30 v.1 v.2.1 v.2.2.1 v.2.2.2 ∧ Interior v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
    Critical p v.1 v.2.1 v.2.2.1 v.2.2.2

theorem early30 (hp : Range29 p) : Valid30 p (site29 p) := by
  obtain ⟨a0,a1,x0,xy,y0,y1,z0,z1⟩:=region29 hp
  refine ⟨?_,interior29 hp,critical29 hp⟩
  change Region30 (hub29 p) (low29 p) (mid29 p) (high29 p)
  exact ⟨by linarith,a1,by linarith,xy,by linarith,by linarith,z0,z1⟩

theorem exists30 (hp : Range30 p) : ∃ v, Valid30 p v := by
  rcases le_total p (1/8) with h|h
  · exact ⟨_,early30 ⟨hp.1,h⟩⟩
  obtain ⟨a,x,y,z,c⟩:=band_solution30 ⟨h,hp.2⟩
  exact ⟨(a,x,y,z),c⟩

open Classical in
def site30 (p : ℝ) : Output4 := if h : Range30 p then (exists30 h).choose else site29 p

def hub30 (p : ℝ) := (site30 p).1
def low30 (p : ℝ) := (site30 p).2.1
def mid30 (p : ℝ) := (site30 p).2.2.1
def high30 (p : ℝ) := (site30 p).2.2.2
def layout30 (p : ℝ) := triple (hub30 p) (low30 p) (mid30 p) (high30 p)

theorem valid30 (hp : Range30 p) : Valid30 p (site30 p) := by
  rw [site30,dif_pos hp]
  exact (exists30 hp).choose_spec

theorem critical30 (hp : Range30 p) : Critical p (hub30 p) (low30 p) (mid30 p) (high30 p) :=
  (valid30 hp).2.2
theorem region30 (hp : Range30 p) : Region30 (hub30 p) (low30 p) (mid30 p) (high30 p) :=
  (valid30 hp).1
theorem interior30 (hp : Range30 p) : Interior (hub30 p) (low30 p) (mid30 p) (high30 p) :=
  (valid30 hp).2.1

theorem interior_order30 (h : Interior a x y z) : Ordered4 a x y z := by
  obtain ⟨l,m,n,r,s⟩:=h
  exact ⟨l.le,m.le,n.le,r.le,s.le⟩

theorem order30 (hp : Range30 p) : Ordered4 (hub30 p) (low30 p) (mid30 p) (high30 p) :=
  interior_order30 (interior30 hp)

#print axioms exists30
#print axioms valid30
end
end LimitPath
