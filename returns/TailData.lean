import Extension
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

namespace Tail
open Shortcuts Path
def eval3 (F : Raw → ℕ) (a b c : Edge) : Profile :=
  ⟨F [a]+F [b]+F [c],F [a,b]+F [a,c]+F [b,c],F [a,b,c]⟩
def blend (v l r t : Profile) (L R : ℕ) : Profile :=
  ⟨v.s+L*l.s+R*r.s+L*R*t.s,v.t+L*l.t+R*r.t+L*R*t.t,v.u+L*l.u+R*r.u+L*R*t.u⟩
def core (a b c : Edge) (L R : ℕ) :=
  blend (eval3 (fun es=>total es 18) a b c)
    (eval3 (fun es=>fromLeft es 18) a b c)
    (eval3 (fun es=>row es 17) a b c) (eval3 (fun es=>part es 0 17) a b c) L R

def size (L R : ℕ) := L+(17+1+R)
theorem eval_eq {a b c : Edge} (ok : confined [a,b,c] 17)
    {F G : Raw → ℕ} (h : ∀ es, confined es 17 → F es=G es) :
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

theorem expand {a b c : Edge} (ok : confined [a,b,c] 17) (L R : ℕ) :
    eval3 (fun es=>total (shift L es) (size L R)) a b c=core a b c L R := by
  unfold core
  rw [←lift3]
  exact eval_eq ok (fun _ h=>extension h L R)

theorem realize {a b c : Edge} (ok : confined [a,b,c] 17) {L R : ℕ}
    (e f g : Chord (size L R)) (d : legal e f g)
    (x : dropEnds e=move L a) (y : dropEnds f=move L b) (z : dropEnds g=move L c) :
    feasible (size L R) (core a b c L R) := by
  refine ⟨e,f,g,d,?_⟩
  rw [← expand ok L R]
  simp only [triple,drop_saving,List.map_cons,List.map_nil,x,y,z]
  rfl

def A := blend ⟨896,1287,505⟩ ⟨167,226,87⟩ ⟨164,227,87⟩ ⟨27,32,12⟩
set_option maxHeartbeats 0 in
theorem tableA :
    eval3 (fun es=>total es 18) (2,10) (2,15) (6,15) = ⟨896,1287,505⟩ ∧
    eval3 (fun es=>fromLeft es 18) (2,10) (2,15) (6,15) = ⟨167,226,87⟩ ∧
    eval3 (fun es=>row es 17) (2,10) (2,15) (6,15) = ⟨164,227,87⟩ ∧
    eval3 (fun es=>part es 0 17) (2,10) (2,15) (6,15) = ⟨27,32,12⟩ := by decide +kernel
theorem realA (L R : ℕ) : feasible (size L R) (A L R) := by
  have eq : core (2,10) (2,15) (6,15) L R = A L R := by
    obtain ⟨u,v,w,t⟩ := tableA
    unfold core A;rw [u,v,w,t]
  rw [←eq]
  apply realize (by unfold confined;decide)
    (⟨L+2,by unfold size;omega⟩,⟨L+10,by unfold size;omega⟩)
    (⟨L+2,by unfold size;omega⟩,⟨L+15,by unfold size;omega⟩)
    (⟨L+6,by unfold size;omega⟩,⟨L+15,by unfold size;omega⟩)
    _ rfl rfl rfl
  simp only [legal,admissible,ne_eq,Prod.mk.injEq,Fin.ext_iff]
  omega

def B := blend ⟨872,1303,503⟩ ⟨161,229,87⟩ ⟨161,229,87⟩ ⟨26,32,12⟩
set_option maxHeartbeats 0 in
theorem tableB :
    eval3 (fun es=>total es 18) (2,10) (2,15) (7,15) = ⟨872,1303,503⟩ ∧
    eval3 (fun es=>fromLeft es 18) (2,10) (2,15) (7,15) = ⟨161,229,87⟩ ∧
    eval3 (fun es=>row es 17) (2,10) (2,15) (7,15) = ⟨161,229,87⟩ ∧
    eval3 (fun es=>part es 0 17) (2,10) (2,15) (7,15) = ⟨26,32,12⟩ := by decide +kernel
theorem realB (L R : ℕ) : feasible (size L R) (B L R) := by
  have eq : core (2,10) (2,15) (7,15) L R = B L R := by
    obtain ⟨u,v,w,t⟩ := tableB
    unfold core B;rw [u,v,w,t]
  rw [←eq]
  apply realize (by unfold confined;decide)
    (⟨L+2,by unfold size;omega⟩,⟨L+10,by unfold size;omega⟩)
    (⟨L+2,by unfold size;omega⟩,⟨L+15,by unfold size;omega⟩)
    (⟨L+7,by unfold size;omega⟩,⟨L+15,by unfold size;omega⟩)
    _ rfl rfl rfl
  simp only [legal,admissible,ne_eq,Prod.mk.injEq,Fin.ext_iff]
  omega

def E := blend ⟨893,1265,498⟩ ⟨164,223,86⟩ ⟨190,259,99⟩ ⟨30,35,13⟩
set_option maxHeartbeats 0 in
theorem tableE :
    eval3 (fun es=>total es 18) (2,11) (2,16) (6,16) = ⟨893,1265,498⟩ ∧
    eval3 (fun es=>fromLeft es 18) (2,11) (2,16) (6,16) = ⟨164,223,86⟩ ∧
    eval3 (fun es=>row es 17) (2,11) (2,16) (6,16) = ⟨190,259,99⟩ ∧
    eval3 (fun es=>part es 0 17) (2,11) (2,16) (6,16) = ⟨30,35,13⟩ := by decide +kernel
theorem realE (L R : ℕ) : feasible (size L R) (E L R) := by
  have eq : core (2,11) (2,16) (6,16) L R = E L R := by
    obtain ⟨u,v,w,t⟩ := tableE
    unfold core E;rw [u,v,w,t]
  rw [←eq]
  apply realize (by unfold confined;decide)
    (⟨L+2,by unfold size;omega⟩,⟨L+11,by unfold size;omega⟩)
    (⟨L+2,by unfold size;omega⟩,⟨L+16,by unfold size;omega⟩)
    (⟨L+6,by unfold size;omega⟩,⟨L+16,by unfold size;omega⟩)
    _ rfl rfl rfl
  simp only [legal,admissible,ne_eq,Prod.mk.injEq,Fin.ext_iff]
  omega

def D := blend ⟨889,1266,498⟩ ⟨194,258,99⟩ ⟨160,224,86⟩ ⟨30,35,13⟩
set_option maxHeartbeats 0 in
theorem tableD :
    eval3 (fun es=>total es 18) (1,10) (1,15) (5,15) = ⟨889,1266,498⟩ ∧
    eval3 (fun es=>fromLeft es 18) (1,10) (1,15) (5,15) = ⟨194,258,99⟩ ∧
    eval3 (fun es=>row es 17) (1,10) (1,15) (5,15) = ⟨160,224,86⟩ ∧
    eval3 (fun es=>part es 0 17) (1,10) (1,15) (5,15) = ⟨30,35,13⟩ := by decide +kernel
theorem realD (L R : ℕ) : feasible (size L R) (D L R) := by
  have eq : core (1,10) (1,15) (5,15) L R = D L R := by
    obtain ⟨u,v,w,t⟩ := tableD
    unfold core D;rw [u,v,w,t]
  rw [←eq]
  apply realize (by unfold confined;decide)
    (⟨L+1,by unfold size;omega⟩,⟨L+10,by unfold size;omega⟩)
    (⟨L+1,by unfold size;omega⟩,⟨L+15,by unfold size;omega⟩)
    (⟨L+5,by unfold size;omega⟩,⟨L+15,by unfold size;omega⟩)
    _ rfl rfl rfl
  simp only [legal,admissible,ne_eq,Prod.mk.injEq,Fin.ext_iff]
  omega

#print axioms realA
#print axioms realB
#print axioms realD
#print axioms realE
end Tail
end Reentry
