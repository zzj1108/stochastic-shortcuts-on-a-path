import SkewCost
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {u v p e : ℝ} {m : D}

structure Trial15 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  h : shortLeft a b c d

def Trial15.plan (w : Trial15) := braid w.a w.b w.c w.d
def Trial15.cost (w : Trial15) (u v : ℝ) := skewC u v w.a w.b w.c w.d
def edge15 : ℝ := 163550351077/1000000000000

def early15 : Trial15 :=
  ⟨18637731904/100000000000,25151382108/100000000000,71519154090/100000000000,
    82293328009/100000000000,by norm_num [shortLeft,Ordered4]⟩
def mid15 : Trial15 :=
  ⟨182757/1000000,260376/1000000,704134/1000000,826207/1000000,by norm_num [shortLeft,Ordered4]⟩
def last15 : Trial15 :=
  ⟨174771/1000000,281289/1000000,681191/1000000,832689/1000000,by norm_num [shortLeft,Ordered4]⟩

theorem Trial15.valid (w : Trial15) : w.plan∈box 3 :=
  (skew_bound w.h (p:=0) le_rfl zero_le_one).1

theorem Trial15.bound (w : Trial15) (l : 0≤p) (r : p≤1) :
    energy w.plan p≤area base+p*w.cost p p := (skew_bound w.h l r).2

def outer15 (t : Trial15) (u v e : ℝ) := ∀ a x y z, Ordered4 a x y z →
    t.cost u v+e<starC false u v a x y z
def inner15 (t : Trial15) (u v e : ℝ) := t.cost u v+e<treeC u v (3/20)
def wide15 (t : Trial15) (u v e : ℝ) := ∀ a b, admissible a b → t.cost u v+e<braidC u v a b

variable {w : Trial15}
theorem outer_interp (l : u≤p) (r : p≤v) (k : u<v)
    (i : outer15 w u u e) (j : outer15 w u v e) (g : outer15 w v v e) : outer15 w p p e := by
  intro a x y z o
  let S:=lineS w.a w.b w.c w.d
  let T:=shortT w.a w.b w.c w.d
  let V:=lineU w.a w.b w.c w.d
  apply sub_pos.mp
  apply polarized (F:=fun s t=>starC false s t a x y z-(w.cost s t+e))
    (i:=starC false 0 0 a x y z-(S+e)) (j:=hj a x y z-(T-2*S))
    (k:=hk a x y z-(S-T+V)) l r k _ (sub_pos.mpr (i a x y z o))
    (sub_pos.mpr (j a x y z o)) (sub_pos.mpr (g a x y z o))
  intro s t
  dsimp only
  rw [hform a x y z s t]
  unfold S T V Trial15.cost skewC;ring

theorem wide_interp (l : u≤p) (r : p≤v) (k : u<v) (a b : ℝ)
    (i : w.cost u u+e<braidC u u a b) (j : w.cost u v+e<braidC u v a b)
    (g : w.cost v v+e<braidC v v a b) : w.cost p p+e<braidC p p a b := by
  let S:=lineS w.a w.b w.c w.d
  let T:=shortT w.a w.b w.c w.d
  let V:=lineU w.a w.b w.c w.d
  apply sub_pos.mp
  apply polarized (F:=fun s t=>braidC s t a b-(w.cost s t+e))
    (i:=symS a b-(S+e)) (j:=bj a b-(T-2*S))
    (k:=bk a b-(S-T+V)) l r k _ (sub_pos.mpr i) (sub_pos.mpr j) (sub_pos.mpr g)
  intro s t
  dsimp only
  rw [bform a b s t]
  unfold S T V Trial15.cost skewC;ring

theorem tree_face (u v a : ℝ) : braidC u v a ((1+a)/3)=treeC u v a := by
  unfold braidC symS symT symU pairSum treeC lineT gap3
  rw [show 1-(1+a)/3=(2-a)/3 by ring,show (1+a-(1+a)/3)/2=(1+a)/3 by ring,
    show (1-a-(1+a)/3)/2=(1-2*a)/3 by ring]
  ring

theorem inner_interp (l : u≤p) (r : p≤v) (k : u<v)
    (i : inner15 w u u e) (j : inner15 w u v e) (g : inner15 w v v e) : inner15 w p p e := by
  unfold inner15 at *
  rw [← tree_face] at i j g ⊢
  exact wide_interp l r k _ _ i j g
#print axioms outer_interp
#print axioms inner_interp
end
end LimitPath
