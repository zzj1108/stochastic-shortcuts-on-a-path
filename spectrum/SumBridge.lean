import Stripe
import RectTable
import RouteTotal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace PathLaw
open Shortcuts
variable {n : Nat}

def cleanGrid (h l m x y : Nat) :=
  away (4*h+4) l x ∧ away (4*h+4) (l+m) x ∧ away (4*h+4) (l+2*m) x ∧
  away (4*h+4) l y ∧ away (4*h+4) (l+m) y ∧ away (4*h+4) (l+2*m) y ∧
  away (4*h+4) (x+m) y

def idealGrid (a b c d x y l m : Nat) :=
  region l m (delta (b-a) (d-c)) (delta (b+a) (d+c))
    (micro a c (delta b d)) (micro b d (delta a c)) x y

theorem mask_exact {l m x y h : Nat} (hz : mask (4*h+4) l m x y=0) :
    cleanGrid h l m x y := by
  have k (w p i : Nat) (e : stripe w p i=0) : away w p i := by
    unfold stripe at e
    unfold away
    split at e
    · omega
    · split at e <;> omega
  unfold mask marks at hz
  unfold cleanGrid
  exact ⟨k _ _ _ (by omega),k _ _ _ (by omega),k _ _ _ (by omega),k _ _ _ (by omega),
    k _ _ _ (by omega),k _ _ _ (by omega),k _ _ _ (by omega)⟩

def volume (l m r a b c d : Nat) :=
  (2*l*r+m*(m+1))*delta (b-a) (d-c) +
  2*(l+r)*m*delta (b+a) (d+c) +
  4*l*m*micro a c (delta b d) + 4*m*r*micro b d (delta a c)

def charge (h n : Nat) := 2*(12*h*(7*n*(2*(4*h+4)+1)))

/-- Integer error bound, uniform in all four displacements. -/
theorem sum_estimate {l m r h : Nat} (a b c d : Fin n)
    (hn : n=l+2*m+r) (ha : close h l a.val) (hc : close h l c.val)
    (hb : close h (l+2*m) b.val) (hd : close h (l+2*m) d.val)
    (reg : ∀ x y : Fin n, cleanGrid h l m x.val y.val →
      joined a b c d x y=idealGrid a.val b.val c.val d.val x.val y.val l m) :
    let Y := profile (a,b) (c,d)
    let V := volume l m r a.val b.val c.val d.val
    4*Y.joint ≤ 2*Y.solo+V+charge h n ∧ 2*Y.solo+V≤4*Y.joint+charge h n := by
  let f := point a b c d
  let g := fun x y => idealGrid a.val b.val c.val d.val x y l m
  let w := 4*h+4
  have cmp (i j : Nat) (hi : i<n) (hj : j<n) :
      f i j≤g i j+12*h*mask w l m i j ∧ g i j≤f i j+12*h*mask w l m i j := by
    have fi : f i j=joined a b c d ⟨i,hi⟩ ⟨j,hj⟩ := by dsimp [f,point];simp [hi,hj]
    rw [fi]
    by_cases z : mask w l m i j=0
    · have gi : joined a b c d ⟨i,hi⟩ ⟨j,hj⟩=g i j :=
        reg _ _ (mask_exact z)
      rw [gi];omega
    have lo : 12*h≤12*h*mask w l m i j :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (by omega))
    have k := joined_bound a b c d ⟨i,hi⟩ ⟨j,hj⟩
    unfold close at ha hb hc hd
    unfold pathDist at k
    have gcap : g i j≤12*h := by
      have A : delta (b.val-a.val) (d.val-c.val)≤4*h := by unfold delta;omega
      have B : delta (b.val+a.val) (d.val+c.val)≤4*h := by unfold delta;omega
      have C : micro a.val c.val (delta b.val d.val)≤2*h := by unfold micro;omega
      have D : micro b.val d.val (delta a.val c.val)≤2*h := by unfold micro;omega
      dsimp [g,idealGrid,region]
      (repeat' split) <;> omega
    omega
  have c₁ := grid_bound (n:=n) (w:=w) (l:=l) (m:=m) (K:=12*h) f g (fun i j hi hj=>(cmp i j hi hj).1)
  have c₂ := grid_bound (n:=n) (w:=w) (l:=l) (m:=m) (K:=12*h) g f (fun i j hi hj=>(cmp i j hi hj).2)
  have p : 2*(profile (a,b) (c,d)).joint=(profile (a,b) (c,d)).solo+box n f :=
    joint_sum a b c d
  have q : 2*box n g = volume l m r a.val b.val c.val d.val := by
    refine (congrArg (fun N => 2*box N g) hn).trans ?_
    exact area l m r (delta (b.val-a.val) (d.val-c.val)) (delta (b.val+a.val) (d.val+c.val))
      (micro a.val c.val (delta b.val d.val)) (micro b.val d.val (delta a.val c.val))
  change box n f ≤ box n g + _ at c₁
  change box n g ≤ box n f + _ at c₂
  dsimp only [w] at c₁ c₂
  dsimp only [charge]
  omega
#print axioms sum_estimate
end PathLaw
