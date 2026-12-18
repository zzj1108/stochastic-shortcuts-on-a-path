import Curve34
import Sort34
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Tube34
open Spread32 Split33


variable {p q : Rate} {u : Trio} {X Y : Site}
def Canon (p : Rate) (X : Site) := Inner X ∧ Win (wire X) p
theorem sorted_rep (h : Tube p) (k : Split33.Sorted p) (w : Win u p) :
    ∃ X : Site, Canon p X ∧ ∃ b : Bool, ∃ σ : Label18, p ∘ σ=p ∧ rep18 (wire X) (b,σ)=u := by
  obtain ⟨X,⟨b,σ⟩,r,e,v,f⟩:=decompose h w
  change Win (wire X) (p ∘ σ.symm) at v
  have t:=sort_unique k σ.symm f
  have a : p ∘ σ=p := by simpa only [forth] using (congrArg (fun v : Rate=>v ∘ σ) t).symm
  rw [t] at v
  exact ⟨X,⟨r,v⟩,b,σ,a,e⟩

theorem canon_unique (h : Tube p) (k : Split33.Sorted p) : ∃! X, Canon p X := by
  obtain ⟨u,w⟩:=winner p
  obtain ⟨X,r,_⟩:=sorted_rep h k w
  exact ⟨X,r,fun Y g=>unique h g.1 r.1 g.2 r.2⟩

theorem classify (h : Tube p) (k : Split33.Sorted p) (r : Canon p X) (u : Trio) :
    Win u p ↔ ∃ b : Bool, ∃ σ : Label18, p ∘ σ=p ∧ rep18 (wire X) (b,σ)=u := by
  constructor
  · intro w
    obtain ⟨Y,j,l⟩:=sorted_rep h k w
    rwa [unique h r.1 j.1 r.2 j.2]
  · rintro ⟨b,σ,a,rfl⟩
    apply (win_rep _).mpr
    change Win _ (p ∘ σ.symm)
    have f : p=p ∘ σ.symm := by simpa only [Split33.back] using (congrArg (fun v : Rate=>v ∘ σ.symm) a)
    rw [←f]
    exact r.2

theorem card (h : Tube p) (k : Split33.Sorted p) (r : Canon p X) : Nat.card (Split33.All p) = Split33.copies p := by
  let f : Bool × Split33.Stab p → Split33.All p := fun t =>
    ⟨rep18 (wire X) (t.1,t.2.val),(classify h k r _).mpr ⟨_,_,t.2.property,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨a,i⟩ ⟨b,j⟩ e
      have v : (a,i.val)=(b,j.val) := unique19 r.1.core (congrArg Subtype.val e)
      exact Prod.ext (congrArg (fun t : Bool × Label18 => t.1) v) (Subtype.ext (congrArg (fun t : Bool × Label18 => t.2) v))
    · rintro ⟨v,g⟩
      obtain ⟨b,σ,j,e⟩:=(classify h k r v).mp g
      exact ⟨(b,⟨σ,j⟩),Subtype.ext e⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,count_stab k,Nat.card_eq_fintype_card,
    Fintype.card_bool]
  unfold Split33.copies
  cases Split33.low p <;> cases Split33.high p <;> decide

theorem sorted_version (h : Tube p) : ∃ σ : Label18, Split33.Sorted (p ∘ σ) := by
  obtain ⟨u,w⟩:=winner p
  obtain ⟨_,t,_,_,_,f⟩:=decompose h w
  exact ⟨t.2.symm,f⟩

theorem classification (hp : Tube p) :
    ∃ σ : Label18, Split33.Sorted (p ∘ σ) ∧ Nat.card (Split33.All p)=Split33.copies (p ∘ σ) ∧
      ∃! X : Site, Canon (p ∘ σ) X := by
  obtain ⟨σ,k⟩:=sorted_version hp
  have c:=canon_unique (hp.perm σ) k
  obtain ⟨X,r,_⟩:=c
  exact ⟨σ,k,(transport p σ).trans (card (hp.perm σ) k r),canon_unique (hp.perm σ) k⟩

#print axioms classify
#print axioms card
#print axioms classification
theorem chambers (h : Tube p) (k : Split33.Sorted p) :
    (∃! X, Canon p X) ∧ Nat.card (Split33.All p)=Split33.copies p ∧
    ∀ X, Canon p X →
      (0<X 0 ∧ X 0<X 1 ∧ X 1<X 2 ∧ X 2<X 3 ∧ X 3<1 ∧ X 1-X 0<X 3-X 2) ∧
      ∀ u, Win u p ↔ ∃ b : Bool, ∃ σ : Label18, p ∘ σ=p ∧ rep18 (wire X) (b,σ)=u := by
  obtain ⟨X,r,_⟩:=canon_unique h k
  exact ⟨canon_unique h k,card h k r,fun _ a=>⟨strict19 a.1.core,classify h k a⟩⟩

#print axioms chambers

end Tube34
end
end LimitPath
