import TreeCost
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a x y z p b u v : ℝ}

def Ordered4 (a x y z : ℝ) : Prop := 0≤a ∧ a≤x ∧ x≤y ∧ y≤z ∧ z≤1

/-- False denotes an outer hub. True denotes an inner hub. -/
def starC (j : Bool) (u v a x y z : ℝ) : ℝ :=
  if j then part a x+part x y+(1-(u+v)/2)*part x z+(u+v)/2*part y z
  else part a x+(1-(u+v)/2)*part a y+(1-u)*(1-v)*part a z+
       (u+v)/2*part x y+((u+v)/2-u*v)*part x z+(u+v)/2*part y z

def gap3 (b : ℝ) := (1-2*b)/3
def treeC (u v b : ℝ) :=
  (1-u)*(1-v)*lineS b ((1+b)/3) ((2-b)/3) (1-b)+
  ((u+v)/2-u*v)*lineT b ((1+b)/3) ((2-b)/3) (1-b) (gap3 b)+
  u*v*lineU b ((1+b)/3) ((2-b)/3) (1-b)

theorem tree_trial (hb : 0≤b) (ht : b≤1/2) (hp : 0≤p) (hq : p≤1) :
    ∃ w : Trio,w∈box 3 ∧ energy w p≤area base+p*treeC p p b := by
  obtain ⟨h,k⟩:=braid_bound (b:=(1+b)/3) (c:=(2-b)/3) (d:=1-b) (l:=gap3 b) hb
    (by linarith) (by unfold gap3;linarith) (by unfold gap3;ring) (by unfold gap3;ring)
    (by unfold gap3;ring) (by ring) hp hq
  refine ⟨_,h,k.trans_eq ?_⟩
  unfold polyCost treeC;ring

def beats (j : Bool) (a x y z b u v : ℝ) := starC j u v a x y z-treeC u v b

theorem combine {j : Bool} (lo : u≤p) (hi : p<v)
    (i : treeC u u b<starC j u u a x y z)
    (m : treeC u v b≤starC j u v a x y z)
    (t : treeC v v b≤starC j v v a x y z) :
    treeC p p b<starC j p p a x y z := by
  let F:=beats j a x y z b
  have e : (v-u)^2*F p p=(v-p)^2*F u u+2*(p-u)*(v-p)*F u v+(p-u)^2*F v v := by
    cases j <;> simp only [F,beats,starC,treeC,Bool.false_eq_true,if_false,if_true] <;> ring
  have h:=sub_nonneg.mpr lo
  have g:=sub_pos.mpr hi
  have f : 0<F u u:=sub_pos.mpr i
  have r : 0≤F u v:=sub_nonneg.mpr m
  have s : 0≤F v v:=sub_nonneg.mpr t
  have q : 0<(v-u)^2*F p p:=by rw [e];positivity
  exact sub_pos.mp (pos_of_mul_pos_right q (sq_nonneg _))
#print axioms combine
end
end LimitPath
