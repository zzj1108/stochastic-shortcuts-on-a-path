import Blocks18
import Deterministic17
import Limits17
import AllOpen17
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

namespace Audit18
variable {a b c d e f : ℝ} {v : V} {w : Trio} {i j k : Fin 3}
theorem crossEq (o : Order16 a b c d) : area (two (a,c) (b,d)) =
    rawX17 a (1-d) (b-a) (c-b) (d-c) (min (b-a) (min (c-b) (d-c))) := by
  have t:=pair_cells o (y:=c) (z:=d) (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨ha,ab,bc,cd,hd⟩:=o
  let s:=min (b-a) (min (c-b) (d-c))
  have p : s≤b-a:=min_le_left _ _
  have q : s≤c-b:=(min_le_right _ _).trans (min_le_left _ _)
  have r : s≤d-c:=(min_le_right _ _).trans (min_le_right _ _)
  have nn : 0≤s:=le_min (sub_nonneg.mpr ab) (le_min (sub_nonneg.mpr bc) (sub_nonneg.mpr cd))
  have v : |a-b|=s ∨ |c-b|=s ∨ |c-d|=s:=by
    rw [abs_sub_comm a b,abs_sub_comm c d,abs_of_nonneg (sub_nonneg.mpr ab),
      abs_of_nonneg (sub_nonneg.mpr bc),abs_of_nonneg (sub_nonneg.mpr cd)]
    rcases min_choice (b-a) (min (c-b) (d-c)) with e|e
    · exact Or.inl e.symm
    · exact Or.inr ((min_choice (c-b) (d-c)).imp (fun f=>(e.trans f).symm) (fun f=>(e.trans f).symm))
  obtain ⟨i,j,k,l,m,n⟩:=data17 (a:=a) (b:=b) (y:=c) (z:=d) (s:=s)
    (by linarith [neg_le_abs (a-b)]) (by linarith [neg_le_abs (a-d)])
    (q.trans (le_abs_self _)) (by linarith [neg_le_abs (c-d)]) v
  dsimp only at t
  rw [i,j,k,l,m,n,cellsX17 a b c d s nn] at t
  exact t

theorem nestEq (o : Order16 a b c d) : area (two (a,d) (b,c)) =
    rawN17 a (1-d) (b-a) (c-b) (d-c) (min (b-a) (d-c)) := by
  have t:=pair_cells o (y:=d) (z:=c) (Or.inr ⟨rfl,rfl⟩)
  obtain ⟨ha,ab,bc,cd,hd⟩:=o
  let s:=min (b-a) (d-c)
  have p : s≤b-a:=min_le_left _ _
  have r : s≤d-c:=min_le_right _ _
  have nn : 0≤s:=le_min (sub_nonneg.mpr ab) (sub_nonneg.mpr cd)
  have v : |a-b|=s ∨ |d-b|=s ∨ |d-c|=s:=by
    rw [abs_sub_comm a b,abs_of_nonneg (sub_nonneg.mpr ab),abs_of_nonneg (sub_nonneg.mpr cd)]
    exact (min_choice (b-a) (d-c)).imp Eq.symm (fun e=>Or.inr e.symm)
  obtain ⟨i,j,k,l,m,n⟩:=data17 (a:=a) (b:=b) (y:=d) (z:=c) (s:=s)
    (by linarith [neg_le_abs (a-b)]) (by linarith [neg_le_abs (a-c)])
    (by linarith [le_abs_self (d-b)]) (r.trans (le_abs_self _)) v
  have g : Pseudo (fourPair a b d c):=inserted (one_pseudo _ _) le_rfl _ _
  dsimp only at t
  rw [i,j,k,l,m,g.sym c d,n,cellsN17 a b c d s nn] at t
  exact t

theorem allT (o : Order3 i j k) (u : Trio) :
 T u=area (two (u i) (u j))+area (two (u i) (u k))+area (two (u j) (u k)) := by
 change T u=score u [j,i]+score u [k,i]+score u [k,j]
 unfold T
 rcases perm3 o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
   try simp only [score_swap u 1 0,score_swap u 2 0,score_swap u 2 1]
 all_goals ring

theorem dfV (v : V) (x y : Lin) : (df x y).val v=x.val v-y.val v := by
 simp [df,Lin.val,sub_eq_add_neg]
theorem oneV (g : p7.val v=1) (x y : Lin) (h : valid (x.val v,y.val v)) :
 (oneC x y).val v=12*single (x.val v,y.val v) := by
 rw [single17 straight_area h]
 simp only [oneC,tail,mid,Cub.val,Lin.val,dfV,g,tails17,gap17]
 push_cast
 ring
theorem crossV (g : p7.val v=1) (l r x y z s : Lin) :
 (crossC l r x y z s).val v =
 12*rawX17 (l.val v) (r.val v) (x.val v) (y.val v) (z.val v) (s.val v) := by
 simp only [crossC,coreC,tail,mid,Cub.val,Lin.val,g,rawX17,tails17,gap17]
 push_cast
 ring
theorem nestV (g : p7.val v=1) (l r x y z s : Lin) :
 (nestC l r x y z s).val v =
 12*rawN17 (l.val v) (r.val v) (x.val v) (y.val v) (z.val v) (s.val v) := by
 simp only [nestC,coreC,tail,mid,Cub.val,Lin.val,dfV,g,rawN17,tails17,gap17]
 push_cast
 ring

def vec (a b c d e f x y z : ℝ) : V := fun i =>
 match i.val with
 | 0 => a
 | 1 => b-a
 | 2 => c-b
 | 3 => d-c
 | 4 => e-d
 | 5 => f-e
 | 6 => 1-f
 | 7 => x
 | 8 => y
 | _ => z
def Coords (v : V) (a b c d e f : ℝ) :=
 p1.val v=a ∧ p2.val v=b ∧ p3.val v=c ∧ p4.val v=d ∧ p5.val v=e ∧ p6.val v=f ∧ p7.val v=1
theorem coords (a b c d e f x y z : ℝ) : Coords (vec a b c d e f x y z) a b c d e f := by
 unfold Coords
 simp only [p7,p6,p5,p4,p3,p2,p1,Lin.val]
 change a=a ∧ a+(b-a)=b ∧ a+(b-a)+(c-b)=c ∧ a+(b-a)+(c-b)+(d-c)=d ∧
   a+(b-a)+(c-b)+(d-c)+(e-d)=e ∧ a+(b-a)+(c-b)+(d-c)+(e-d)+(f-e)=f ∧
   a+(b-a)+(c-b)+(d-c)+(e-d)+(f-e)+(1-f)=1
 repeat' first | constructor | ring
def Sorted (a b c d e f : ℝ) := 0≤a ∧ a≤b ∧ b≤c ∧ c≤d ∧ d≤e ∧ e≤f ∧ f≤1 ∧ c-a≤f-d
theorem fuseV {x y z : ℝ} (o : Sorted a b c d e f)
 (h : ∀ i, (w i).1∈[a,b,c,d,e,f] ∧ (w i).2∈[a,b,c,d,e,f]) :
 fuseC.val (vec a b c d e f x y z)≤12*U w := by
 obtain ⟨l,i,j,k,t,u,r,_⟩ := o
 have q := fused16 l i j k t u r h
 rw [straight_area] at q
 obtain ⟨h1,_,_,_,_,h6,h7⟩ := coords a b c d e f x y z
 simp only [fuseC,coreC,tail,mid,Cub.val,Lin.val,dfV,h1,h6,h7]
 unfold part gain at q
 push_cast
 let V0 := vec a b c d e f x y z
 have v1 : V0 1=b-a := rfl
 have v2 : V0 2=c-b := rfl
 have v3 : V0 3=d-c := rfl
 have v4 : V0 4=e-d := rfl
 have v5 : V0 5=f-e := rfl
 dsimp only [V0] at v1 v2 v3 v4 v5
 rw [v1,v2,v3,v4,v5]
 linarith only [q]
end Audit18
end
end LimitPath
