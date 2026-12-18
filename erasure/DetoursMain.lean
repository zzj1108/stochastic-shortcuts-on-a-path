import FaultMain
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ} {x y z a b : V}
noncomputable section
variable {F : Finset (V×V)}
def project (G : Net V) (x z : V) :=
  if h : ∃ a,a∈G.N x ∧ a∈G.N z then Classical.choose h else x
theorem Moore.project_eq (h : Moore G k) (e : x≠z) (p : a∈G.N x) (q : a∈G.N z) :
    project G x z=a:=by
  have t : ∃ a,a∈G.N x ∧ a∈G.N z:=⟨a,p,q⟩
  rw [project,dif_pos t]
  exact h.only e (Classical.choose_spec t).1 (Classical.choose_spec t).2 p q

def tag (G : Net V) (x y : V) (e : V×V) :=
  if e.1∈G.N x then e.1 else if e.2∈G.N x then e.2
  else project G x (if e.1=y then e.2 else e.1)
theorem spare (h : Moore G k) (g : F.card<k) (x y : V) :
    ∃ a,a∈G.N x ∧ a∉F.image (tag G x y):=by
  by_contra! m
  have t : G.N x ⊆ F.image (tag G x y):=fun a p=>m a p
  have f:=(card_le_card t).trans card_image_le
  rw [h.deg] at f
  omega
theorem safe {a b : V} (p : b∈G.N a) (g : z∉F.image (tag G x y))
    (m : tag G x y (a,b)=z) (n : tag G x y (b,a)=z) : damaged G F a b:=
  ⟨p,fun t=>g (mem_image.mpr ⟨_,t,m⟩),fun t=>g (mem_image.mpr ⟨_,t,n⟩)⟩

theorem Moore.three (h : Moore G k) (g : F.card<k) (n : x≠y) (e : y∉G.N x) :
    ∃ r,r≤3 ∧ Walk (damaged G F) x y r:=by
  obtain ⟨a,p,t⟩:=spare h g x y
  have f : damaged G F x a:=safe p t (by simp [tag,G.loop,p]) (by simp [tag,p])
  have i : a≠y:=by rintro rfl;exact e p
  by_cases u : y∈G.N a
  · have j:=safe u t (by simp [tag,p]) (by simp [tag,p,e])
    exact ⟨2,by decide,.cons f (.cons j (.nil _))⟩
  obtain ⟨b,q,r⟩:=h.via i u
  have v : b∉G.N x:=fun s=>h.triangle p s q
  have w : b≠x:=by rintro rfl;exact e (G.sym r)
  have j:=safe q t (by simp [tag,p]) (by simp [tag,v,p])
  have l : b≠y:=by rintro rfl;exact G.loop _ r
  have z:=h.project_eq w.symm p (G.sym q)
  have m:=safe (G.sym r) t (by simp [tag,v,e,l,z]) (by simp [tag,v,e,z])
  exact ⟨3,by decide,.cons f (.cons j (.cons m (.nil _)))⟩

theorem Moore.four (h : Moore G k) (g : F.card<k) (e : y∈G.N x)
    (lost : ¬damaged G F x y) : IsDist (damaged G F) x y 4:=by
  obtain ⟨a,p,t⟩:=spare h g x y
  have f : damaged G F x a:=safe p t (by simp [tag,G.loop,p]) (by simp [tag,p])
  have i : a≠y:=by rintro rfl;exact lost f
  have u : y∉G.N a:=fun q=>h.triangle p e q
  obtain ⟨r,s,w⟩:=h.three g i u
  have m:=h.no_short e (S:=damaged G F) (fun _ _ z=>z.1) lost
  have f' : Walk (damaged G F) x y (1+r):=.cons f w
  have t':=m _ f'
  rw [show 1+r=4 by omega] at f'
  exact ⟨f',m⟩

theorem Moore.diameter (h : Moore G k) (g : F.card<k) (x y : V) :
    ∃ r,r≤4 ∧ Walk (damaged G F) x y r:=by
  by_cases n : x=y
  · subst y;exact ⟨0,by decide,.nil x⟩
  by_cases e : y∈G.N x
  · by_cases v : damaged G F x y
    · exact ⟨1,by decide,.cons v (.nil y)⟩
    · exact ⟨4,le_rfl,(h.four g e v).1⟩
  obtain ⟨r,s,w⟩:=h.three g n e
  exact ⟨r,by omega,w⟩
#print axioms Moore.three
#print axioms Moore.four
#print axioms Moore.diameter
end
end Shortcuts.Horizon
