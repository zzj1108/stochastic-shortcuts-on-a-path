import Sound
import Check
import Mathlib.Algebra.BigOperators.Ring.Finset
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Ladder
open Finset

theorem split_sum (f : ℤ → ℤ) {a b c : ℤ} (l : a≤b) (h : b≤c) :
    ∑ i ∈ Ico a c, f i = (∑ i ∈ Ico a b, f i) + ∑ i ∈ Ico b c, f i := by
  have u : Ico a c=Ico a b ∪ Ico b c := by ext i;simp;omega
  rw [u,sum_union]
  exact disjoint_left.mpr (by intro i m n;simp at m n;omega)

theorem telescoping (f g : ℤ → ℤ) (h : ∀ i, f i=g (i+1)-g i)
    {a b : ℤ} (m : a≤b) : ∑ i∈Ico a b, f i=g b-g a := by
  refine Int.le_induction (P:=fun z=>∑ i∈Ico a z,f i=g z-g a) (by simp) ?_ b m
  intro z hz ih
  have one : Ico z (z+1)={z} := by ext;simp;omega
  rw [split_sum f hz (by omega : z≤z+1),ih,one,sum_singleton,h];ring

theorem linear_sum (a b : ℤ) {l r : ℤ} (h : l≤r) :
    2*∑ j∈Ico l r, (a+b*j)=(r-l)*(2*a+b*(l+r-1)) := by
  rw [mul_sum,telescoping _ (fun z=>2*a*z+b*z*(z-1)) (by intro i;ring) h];ring

theorem quad_sum (a b c d : ℤ) {l r : ℤ} (h : l≤r) :
    6*∑ i∈Ico l r, (a+b*i)*(c+d*i)=anti a b c d r-anti a b c d l := by
  rw [mul_sum];apply telescoping _ _ _ h;intro i;unfold anti;ring

def sectionSum (t : ℤ) (a b : Line) (c d : Cut) (f : ℤ → ℤ → ℤ) :=
  ∑ i∈Ico (a.atK t) (b.atK t), ∑ j∈Ico (c.atX t i) (d.atX t i), f i j

variable {m k : ℤ} {s : Family} {a b : Line} {c d : Cut} {z : Form}

theorem dxOK (h : ge m (dx a b)=true) (hk : m≤k) : a.atK k≤b.atK k := by
  have := ge_sound h hk
  simp only [dx,Line.atK] at *
  linarith
theorem dyOK (h : ge m (lower a b (dy c d))=true) (hk : m≤k)
    (i : ℤ) (q : i∈Ico (a.atK k) (b.atK k)) : c.atX k i ≤ d.atX k i := by
  have p := mem_Ico.mp q
  have g := lower_sound h hk p.1 p.2
  simp only [dy,Cut.atX] at *
  linarith

theorem tile_sum (h : a.atK k≤b.atK k) (g : ge m (lower a b (dy c d))=true)
    (hk : m≤k) (q : run ⟨m,a,b,c,d⟩ s X Y=some z) :
    12*sectionSum k a b c d (dist (net s k))=tile a b c d z k := by
  unfold tile sectionSum
  dsimp only
  rw [← quad_sum _ _ _ _ h,show (12:ℤ)=6*2 by decide,mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl;intro i hi
  have u := dyOK g hk i hi
  have e : ∑ j∈Ico (c.atX k i) (d.atX k i),dist (net s k) i j =
      ∑ j∈Ico (c.atX k i) (d.atX k i), (z.k*k+z.x*i+z.c+z.y*j) := by
    apply sum_congr rfl;intro j hj
    obtain ⟨p,r⟩ := mem_Ico.mp hi
    obtain ⟨w,t⟩ := mem_Ico.mp hj
    have y := run_sound q (show Inside ⟨m,a,b,c,d⟩ k i j from ⟨hk,p,r,w,t⟩)
    simp only [X,Y,Form.atXY,zero_mul,one_mul,zero_add,add_zero] at y
    rw [y];ring
  rw [e,linear_sum _ _ u];unfold Cut.atX;ring

def cost (n : ℤ) (es : Net) :=
  ∑ i∈Ico 0 n, ∑ j∈Ico i n, dist es i j

variable {cap : Line}
def border (cap : Line) : Cut := ⟨cap.k,0,cap.c⟩
theorem row_sound {w : Strip} (h : a.atK k≤b.atK k) (hk : m≤k)
    (q : stripEnd cap m s a b c w=true) :
    (∀ i∈Ico (a.atK k) (b.atK k), c.atX k i≤(border cap).atX k i) ∧
    12*sectionSum k a b c (border cap) (dist (net s k))=stripe a b k c w := by
  induction w generalizing c with
  | nil =>
      simp only [stripEnd,decide_eq_true_eq] at q
      subst c;simp [sectionSum,stripe,border]
  | cons z w ih =>
      obtain ⟨d,f⟩ := z
      simp only [stripEnd,Bool.and_eq_true,decide_eq_true_eq] at q
      obtain ⟨⟨g,x⟩,y⟩ := q
      obtain ⟨bd,t⟩ := ih y
      refine ⟨fun i p=>(dyOK g hk i p).trans (bd i p),?_⟩
      rw [stripe,← t,← tile_sum h g hk x,← mul_add]
      unfold sectionSum;rw [← sum_add_distrib]
      exact congrArg (fun n : ℤ =>12*n) (sum_congr rfl fun i p=>split_sum _ (dyOK g hk i p) (bd i p))

theorem whole {w : Atlas} (hk : m≤k) (q : atlasEnd cap m s a w=true) :
    a.atK k ≤ cap.atK k ∧ 12*(∑ i∈Ico (a.atK k) (cap.atK k),
      ∑ j∈Ico i (cap.atK k), dist (net s k) i j) = total k a w := by
  induction w generalizing a with
  | nil =>
      simp only [atlasEnd,decide_eq_true_eq] at q;subst a;simp [total]
  | cons z w ih =>
      obtain ⟨b,f⟩ := z
      simp only [atlasEnd,Bool.and_eq_true] at q
      obtain ⟨⟨u,v⟩,z⟩ := q
      obtain ⟨l,r⟩ := ih z
      have p := dxOK u hk
      refine ⟨p.trans l,?_⟩
      rw [split_sum _ p l,mul_add,r,total,← (row_sound p hk v).2]
      simp [sectionSum,diag,border,Cut.atX,Line.atK]

theorem certified {w : Atlas} (q : atlasEnd cap m s start w=true) (hk : m≤k) :
    12*cost (cap.atK k) (net s k) = total k start w := by
  simpa [cost,Line.atK,start,last] using (whole hk q).2

#print axioms certified
end Ladder
