import Extension
import Steps21
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

namespace Tail.Small
open Reentry.Tail
open Shortcuts Path Terminal
def eval3 (F : Raw → ℕ) (a b c : Edge) : Profile :=
  ⟨F [a]+F [b]+F [c],F [a,b]+F [a,c]+F [b,c],F [a,b,c]⟩
def blend (v l r t : Profile) (L R : ℕ) : Profile :=
  ⟨v.s+L*l.s+R*r.s+L*R*t.s,v.t+L*l.t+R*r.t+L*R*t.t,v.u+L*l.u+R*r.u+L*R*t.u⟩
def core (a b c : Edge) (L R : ℕ) :=
  blend (eval3 (fun es=>total es 7) a b c)
    (eval3 (fun es=>fromLeft es 7) a b c)
    (eval3 (fun es=>row es 6) a b c) (eval3 (fun es=>part es 0 6) a b c) L R

def size (L R : ℕ) := L+(6+1+R)
theorem eval_eq {a b c : Edge} (ok : confined [a,b,c] 6)
    {F G : Raw → ℕ} (h : ∀ es, confined es 6 → F es=G es) :
    eval3 F a b c=eval3 G a b c := by
  have t (es : Raw) (hh : ∀ j∈es, j∈[a,b,c]) := h es (fun e u=>ok e (hh e u))
  unfold eval3
  rw [t [a] (by simp),t [b] (by simp),t [c] (by simp),
    t [a,b] (by simp),t [a,c] (by simp),t [b,c] (by simp),t [a,b,c] (by simp)]

theorem lift3 (a b c : Edge) (F G I J : Raw → ℕ) (L R : ℕ) :
    eval3 (fun es => F es+L*G es+R*I es+L*R*J es) a b c =
    blend (eval3 F a b c) (eval3 G a b c) (eval3 I a b c) (eval3 J a b c) L R := by
  simp only [eval3,blend]
  congr 1 <;> ring

theorem expand {a b c : Edge} (ok : confined [a,b,c] 6) (L R : ℕ) :
    eval3 (fun es=>total (shift L es) (size L R)) a b c=core a b c L R := by
  unfold core
  rw [←lift3]
  exact eval_eq ok (fun _ h=>extension h L R)

theorem lift {a b c : Edge} (ok : confined [a,b,c] 6) {L R : ℕ}
    (e f g : Chord (size L R))
    (x : dropEnds e=move L a) (y : dropEnds f=move L b) (z : dropEnds g=move L c) :
    triple e f g=core a b c L R := by
  rw [← expand ok L R]
  simp only [triple,drop_saving,List.map_cons,List.map_nil,x,y,z]
  rfl

def right (L:ℕ) := 4*L+9
def order (L:ℕ) := size L (right L)
theorem total_order (L:ℕ) : order L=5*L+16 := by unfold order right size;omega
def fixed (L:ℕ) : Chord (order L) :=
  (⟨L,by rw [total_order];omega⟩,⟨L+2,by rw [total_order];omega⟩)
def wide (L:ℕ) : Chord (order L) :=
  (⟨L,by rw [total_order];omega⟩,⟨L+6,by rw [total_order];omega⟩)

def leftPlan (L:ℕ) := blend ⟨35,53,21⟩ ⟨21,29,11⟩ ⟨17,26,10⟩ ⟨9,13,5⟩ L (right L)
def leftPlanEdge (L:ℕ) : Chord (order L) :=
  (⟨L+1,by rw [total_order];omega⟩,⟨L+5,by rw [total_order];omega⟩)
theorem leftPlan_eval :
    eval3 (fun es=>total es 7) (0,2) (0,6) (1,5) = ⟨35,53,21⟩ ∧
    eval3 (fun es=>fromLeft es 7) (0,2) (0,6) (1,5) = ⟨21,29,11⟩ ∧
    eval3 (fun es=>row es 6) (0,2) (0,6) (1,5) = ⟨17,26,10⟩ ∧
    eval3 (fun es=>part es 0 6) (0,2) (0,6) (1,5) = ⟨9,13,5⟩ := by decide +kernel
theorem leftPlan_ok (L:ℕ) :
    legal (fixed L) (wide L) (leftPlanEdge L) ∧
    triple (fixed L) (wide L) (leftPlanEdge L)=leftPlan L := by
  constructor
  · simp only [legal,admissible,ne_eq,Prod.mk.injEq,Fin.ext_iff,fixed,wide,leftPlanEdge]
    omega
  · have eq : core (0,2) (0,6) (1,5) L (right L)=leftPlan L:=by
      obtain ⟨u,v,w,t⟩:=leftPlan_eval
      unfold core leftPlan
      rw [u,v,w,t]
    rw [← eq]
    exact lift (by unfold confined;decide) _ _ _ rfl rfl rfl

def movedPlan (L:ℕ) := blend ⟨31,52,20⟩ ⟨18,29,11⟩ ⟨16,27,10⟩ ⟨8,13,5⟩ L (right L)
def movedPlanEdge (L:ℕ) : Chord (order L) :=
  (⟨L+2,by rw [total_order];omega⟩,⟨L+5,by rw [total_order];omega⟩)
theorem movedPlan_eval :
    eval3 (fun es=>total es 7) (0,2) (0,6) (2,5) = ⟨31,52,20⟩ ∧
    eval3 (fun es=>fromLeft es 7) (0,2) (0,6) (2,5) = ⟨18,29,11⟩ ∧
    eval3 (fun es=>row es 6) (0,2) (0,6) (2,5) = ⟨16,27,10⟩ ∧
    eval3 (fun es=>part es 0 6) (0,2) (0,6) (2,5) = ⟨8,13,5⟩ := by decide +kernel
theorem movedPlan_ok (L:ℕ) :
    legal (fixed L) (wide L) (movedPlanEdge L) ∧
    triple (fixed L) (wide L) (movedPlanEdge L)=movedPlan L := by
  constructor
  · simp only [legal,admissible,ne_eq,Prod.mk.injEq,Fin.ext_iff,fixed,wide,movedPlanEdge]
    omega
  · have eq : core (0,2) (0,6) (2,5) L (right L)=movedPlan L:=by
      obtain ⟨u,v,w,t⟩:=movedPlan_eval
      unfold core movedPlan
      rw [u,v,w,t]
    rw [← eq]
    exact lift (by unfold confined;decide) _ _ _ rfl rfl rfl

def better (L:ℕ) := blend ⟨33,51,19⟩ ⟨20,29,11⟩ ⟨20,31,11⟩ ⟨10,14,5⟩ L (right L)
def betterEdge (L:ℕ) : Chord (order L) :=
  (⟨L+1,by rw [total_order];omega⟩,⟨L+6,by rw [total_order];omega⟩)
theorem better_eval :
    eval3 (fun es=>total es 7) (0,2) (0,6) (1,6) = ⟨33,51,19⟩ ∧
    eval3 (fun es=>fromLeft es 7) (0,2) (0,6) (1,6) = ⟨20,29,11⟩ ∧
    eval3 (fun es=>row es 6) (0,2) (0,6) (1,6) = ⟨20,31,11⟩ ∧
    eval3 (fun es=>part es 0 6) (0,2) (0,6) (1,6) = ⟨10,14,5⟩ := by decide +kernel
theorem better_ok (L:ℕ) :
    legal (fixed L) (wide L) (betterEdge L) ∧
    triple (fixed L) (wide L) (betterEdge L)=better L := by
  constructor
  · simp only [legal,admissible,ne_eq,Prod.mk.injEq,Fin.ext_iff,fixed,wide,betterEdge]
    omega
  · have eq : core (0,2) (0,6) (1,6) L (right L)=better L:=by
      obtain ⟨u,v,w,t⟩:=better_eval
      unfold core better
      rw [u,v,w,t]
    rw [← eq]
    exact lift (by unfold confined;decide) _ _ _ rfl rfl rfl

theorem adjacent (L:ℕ) : Neighbors (leftPlan L) (movedPlan L) (order L) := by
  obtain ⟨a,b⟩:=leftPlan_ok L
  obtain ⟨c,d⟩:=movedPlan_ok L
  exact ⟨_,_,_,_,a,c,Or.inr ⟨rfl,by simp only [leftPlanEdge,movedPlanEdge];omega,
    by simp only [leftPlanEdge,movedPlanEdge];omega⟩,b,d⟩

theorem parabola (L:ℕ) (x:ℝ) :
    gap (leftPlan L) (movedPlan L) x=(x-(2*L+4))^2-3 := by
  simp only [gap,A,B,C,leftPlan,movedPlan,blend,right]
  push_cast
  ring

theorem competitor (L:ℕ) (x:ℝ) (h:0<x) :
    feasible (order L) (better L) ∧
    score (leftPlan L) x < score (better L) x ∧ score (movedPlan L) x < score (better L) x := by
  obtain ⟨j,k⟩:=better_ok L
  refine ⟨⟨_,_,_,j,k⟩,?_⟩
  simp only [score,leftPlan,movedPlan,better,blend,right]
  push_cast
  constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) L,sq_nonneg x,sq_nonneg (L:ℝ),
    show 0≤(L:ℝ)*x by positivity, show 0≤(L:ℝ)*x^2 by positivity,
    show 0≤(L:ℝ)^2*x by positivity]

#print axioms adjacent
#print axioms parabola
#print axioms competitor
end Tail.Small
end Reentry
