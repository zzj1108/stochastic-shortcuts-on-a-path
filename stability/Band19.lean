import Rigid19
import Merge19
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

variable {p a b c d : ℝ} {w : Trio}
theorem different19 (h : region19 a b c d) (g : Perm18 (braid a b c d) w) :
 ¬ Perm18 (braid a b c d) (flipped w) := by
 obtain ⟨i,j,k,_,f,g1,_⟩ := g
 rintro ⟨r,s,t,o,x1,x2,x3⟩
 rw [braid0] at f
 rw [braid1] at g1
 have bnd (n : Fin 3) : a≤(flipped w n).1 ∧ (flipped w n).1≤b := by
   have ab:=(strict19 h).2.1.le
   rcases cover3 r s t n o with e|e|e
   · rw [e,← x1,braid0]; exact ⟨le_rfl,ab⟩
   · rw [e,← x2,braid1]; exact ⟨le_rfl,ab⟩
   · rw [e,← x3,braid2]; exact ⟨ab,le_rfl⟩
 have v:=(bnd i).2
 have u:=(bnd j).1
 simp only [flipped,flipEdge,← f] at v
 simp only [flipped,flipEdge,← g1] at u
 linarith only [v,u,(strict19 h).2.2.2.2.2]

theorem interval19 (hp : prob16 p) :
 ∃ a b c d : ℝ, region19 a b c d ∧ (0<a ∧ a<b ∧ b<c ∧ c<d ∧ d<1 ∧ b-a<d-c) ∧
 Best (braid a b c d) p ∧
 (∀ w : Trio, Best w p ↔ Orbit18 (braid a b c d) w) ∧
 (∀ w : Trio, Perm18 (braid a b c d) w → ¬ Perm18 (braid a b c d) (flipped w)) := by
 obtain ⟨w,t⟩:=best_exists 3 p
 obtain ⟨a,b,c,d,h,u,_⟩:=sites19 hp t
 refine ⟨a,b,c,d,h,strict19 h,u,?_,fun _=>different19 h⟩
 intro v
 refine ⟨fun hv=>?_,orbitBest18 u⟩
 obtain ⟨i,j,k,l,o,r,m⟩:=sites19 hp hv
 obtain ⟨e,f,g,q⟩:=same19 hp h o u r
 rwa [e,f,g,q] at m
#print axioms interval19

theorem distinct19 (h : region19 a b c d) : Function.Injective (braid a b c d) := by
 have g := strict19 h
 have l : a≠b := g.2.1.ne
 have r : c≠d := g.2.2.2.1.ne
 intro i j
 rcases cover3 0 1 2 i (by unfold Order3; decide) with rfl|rfl|rfl <;>
   rcases cover3 0 1 2 j (by unfold Order3; decide) with rfl|rfl|rfl <;>
     simp [braid0,braid1,braid2,l,l.symm,r,r.symm]

theorem unique19 (h : region19 a b c d) : Function.Injective (rep18 (braid a b c d)) := by
 let u := braid a b c d
 have g (s t : Label18) (e : u ∘ s = u ∘ t) : s=t :=
   Equiv.ext (fun i=>distinct19 h (congrFun e i))
 have sep (s t : Label18) (e : u ∘ s = flipped (u ∘ t)) : False := by
   apply different19 h (w:=u ∘ t) (labels18.mpr ⟨t,rfl⟩)
   exact labels18.mpr ⟨s,e⟩
 rintro ⟨_|_,s⟩ ⟨_|_,t⟩ e
 · rw [g s t e]
 · exact (sep s t e).elim
 · exact (sep t s e.symm).elim
 · change flipped (u ∘ s) = flipped (u ∘ t) at e
   have k := congrArg flipped e
   rw [reflectTwice18,reflectTwice18] at k
   rw [g s t k]

def All19 (p : ℝ) := {w : Trio // Best w p}
theorem twelve19 (hp : prob16 p) : Nat.card (All19 p) = 12 := by
 obtain ⟨a,b,c,d,h,_,best,iffBest,_⟩ := interval19 hp
 let u := braid a b c d
 let f : Bool × Label18 → All19 p := fun t => ⟨rep18 u t,orbitBest18 best (both18 u t)⟩
 have bij : Function.Bijective f := by
   refine ⟨fun _ _ e=>unique19 h (congrArg Subtype.val e),?_⟩
   rintro ⟨w,hw⟩
   rcases (iffBest w).mp hw with g|g
   · obtain ⟨s,e⟩ := labels18.mp g
     exact ⟨(false,s),Subtype.ext e⟩
   · obtain ⟨s,e⟩ := labels18.mp g
     exact ⟨(true,s),Subtype.ext ((congrArg flipped e).trans (reflectTwice18 w))⟩
 rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,
   Fintype.card_prod,Fintype.card_bool,Fintype.card_perm,Fintype.card_fin]
 rfl

#print axioms twelve19

end
end LimitPath
