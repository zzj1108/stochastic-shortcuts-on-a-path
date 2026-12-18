import Growth33
import Count33
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Split33
open Spread32

variable {p q : Rate} {u : Trio} {X Y : Site}
abbrev All (p : Rate) := {u : Trio // Win u p}
def Canon (p : Rate) (X : Site) := Tight X ∧ Win (wire X) p
def copies (p : Rate) : ℕ :=
  if low p && high p then 12 else if low p || high p then 4 else 2

theorem sorted_rep (h : Local p) (k : Sorted p) (w : Win u p) :
    ∃ X : Site, Canon p X ∧ ∃ b : Bool, ∃ σ : Label18, p ∘ σ=p ∧ rep18 (wire X) (b,σ)=u := by
  obtain ⟨X,⟨b,σ⟩,r,e,v⟩:=decompose h w
  change Win (wire X) (p ∘ σ.symm) at v
  have t:=sort_unique k σ.symm (assigned (h.perm _) r v)
  have a : p ∘ σ=p := by simpa only [forth] using (congrArg (fun v : Rate=>v ∘ σ) t).symm
  rw [t] at v
  exact ⟨X,⟨r,v⟩,b,σ,a,e⟩

theorem canon_unique (h : Local p) (k : Sorted p) : ∃! X, Canon p X := by
  obtain ⟨u,w⟩:=winner p
  obtain ⟨X,r,_⟩:=sorted_rep h k w
  exact ⟨X,r,fun Y g=>unique h g.1 r.1 g.2 r.2⟩

theorem classify (h : Local p) (k : Sorted p) (r : Canon p X) (u : Trio) :
    Win u p ↔ ∃ b : Bool, ∃ σ : Label18, p ∘ σ=p ∧ rep18 (wire X) (b,σ)=u := by
  constructor
  · intro w
    obtain ⟨Y,j,l⟩:=sorted_rep h k w
    rwa [unique h r.1 j.1 r.2 j.2]
  · rintro ⟨b,σ,a,rfl⟩
    apply (win_rep _).mpr
    change Win _ (p ∘ σ.symm)
    have f : p=p ∘ σ.symm := by simpa only [back] using (congrArg (fun v : Rate=>v ∘ σ.symm) a)
    rw [←f]
    exact r.2

theorem card (h : Local p) (k : Sorted p) (r : Canon p X) : Nat.card (All p) = copies p := by
  let f : Bool × Stab p → All p := fun t =>
    ⟨rep18 (wire X) (t.1,t.2.val),(classify h k r _).mpr ⟨_,_,t.2.property,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨a,i⟩ ⟨b,j⟩ e
      have v : (a,i.val)=(b,j.val) := unique18 r.1.region (congrArg Subtype.val e)
      exact Prod.ext (congrArg (fun t : Bool × Label18 => t.1) v) (Subtype.ext (congrArg (fun t : Bool × Label18 => t.2) v))
    · rintro ⟨v,g⟩
      obtain ⟨b,σ,j,e⟩:=(classify h k r v).mp g
      exact ⟨(b,⟨σ,j⟩),Subtype.ext e⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,count_stab k,Nat.card_eq_fintype_card,
    Fintype.card_bool]
  unfold copies
  cases low p <;> cases high p <;> decide

theorem sorted_version (h : Local p) : ∃ σ : Label18, Sorted (p ∘ σ) := by
  obtain ⟨u,w⟩:=winner p
  obtain ⟨X,t,r,_,v⟩:=decompose h w
  exact ⟨t.2.symm,assigned (h.perm _) r v⟩

theorem transport (p : Rate) (σ : Label18) :
    Nat.card (All p) = Nat.card (All (p ∘ σ)) := by
  let e : All p ≃ All (p ∘ σ) := {
    toFun := fun w=>⟨w.val ∘ σ,w.property.perm σ⟩
    invFun := fun v=>⟨v.val ∘ σ.symm,by simpa only [back] using v.property.perm σ.symm⟩
    left_inv := fun w=>Subtype.ext (back w.val σ)
    right_inv := fun w=>Subtype.ext (forth w.val σ) }
  exact Nat.card_congr e

theorem classification (hp : Local p) :
    ∃ σ : Label18, Sorted (p ∘ σ) ∧ Nat.card (All p)=copies (p ∘ σ) ∧
      ∃! X : Site, Canon (p ∘ σ) X := by
  obtain ⟨σ,k⟩:=sorted_version hp
  have c:=canon_unique (hp.perm σ) k
  obtain ⟨X,r,_⟩:=c
  exact ⟨σ,k,(transport p σ).trans (card (hp.perm σ) k r),canon_unique (hp.perm σ) k⟩

#print axioms classify
#print axioms card
#print axioms classification
end Split33
end
end LimitPath
