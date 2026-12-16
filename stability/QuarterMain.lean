import Global18
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section

abbrev Label18 := Equiv.Perm (Fin 3)
abbrev All18 := {w : Trio // Best w (1/4)}
variable {u w : Trio} {a b c d : ℝ}
theorem reflectTwice18 (w : Trio) : flipped (flipped w)=w := by
 funext i
 simp [flipped,flipEdge]
theorem labels18 : Perm18 u w ↔ ∃ σ : Label18, u ∘ σ = w := by
 constructor
 · rintro ⟨i,j,k,o,x,y,z⟩
   let f : Fin 3 → Fin 3 := fun t => if t=0 then i else if t=1 then j else k
   have onto : Function.Surjective f := by
     intro t
     rcases cover3 i j k t o with rfl|rfl|rfl
     · exact ⟨0,rfl⟩
     · exact ⟨1,rfl⟩
     · exact ⟨2,rfl⟩
   let σ : Label18 := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp onto)
   have g : ∀ r, u r=w (σ r) := by
     intro r
     rcases cover3 0 1 2 r (by unfold Order3; decide) with rfl|rfl|rfl
     · exact x
     · exact y
     · exact z
   refine ⟨σ.symm,?_⟩
   funext r
   exact (g (σ.symm r)).trans (congrArg w (σ.apply_symm_apply r))
 · rintro ⟨σ,rfl⟩
   refine ⟨σ.symm 0,σ.symm 1,σ.symm 2,?_,?_⟩
   · simp [Order3]
   · simp [Matching]
def rep18 (u : Trio) (t : Bool × Label18) : Trio :=
 if t.1 then flipped (u ∘ t.2) else u ∘ t.2

theorem both18 (u : Trio) (t : Bool × Label18) : Orbit18 u (rep18 u t) := by
 rcases t with ⟨_|_,σ⟩
 · exact Or.inl (labels18.mpr ⟨σ,rfl⟩)
 · right
   change Perm18 u (flipped (flipped (u ∘ σ)))
   rw [reflectTwice18]
   exact labels18.mpr ⟨σ,rfl⟩
theorem distinct18 (h : region16 a b c d) : Function.Injective (braid a b c d) := by
 have g := ordered16 h
 have l : a≠b := g.2.1.ne
 have r : c≠d := g.2.2.2.1.ne
 intro i j
 rcases cover3 0 1 2 i (by unfold Order3; decide) with rfl|rfl|rfl <;>
   rcases cover3 0 1 2 j (by unfold Order3; decide) with rfl|rfl|rfl <;>
     simp [braid0,braid1,braid2,l,l.symm,r,r.symm]

theorem unique18 (h : region16 a b c d) : Function.Injective (rep18 (braid a b c d)) := by
 let u := braid a b c d
 have g (s t : Label18) (e : u ∘ s = u ∘ t) : s=t :=
   Equiv.ext (fun i=>distinct18 h (congrFun e i))
 have sep (s t : Label18) (e : u ∘ s = flipped (u ∘ t)) : False := by
   apply different18 h (w:=u ∘ t) (labels18.mpr ⟨t,rfl⟩)
   exact labels18.mpr ⟨s,e⟩
 rintro ⟨_|_,s⟩ ⟨_|_,t⟩ e
 · rw [g s t e]
 · exact (sep s t e).elim
 · exact (sep t s e.symm).elim
 · change flipped (u ∘ s) = flipped (u ∘ t) at e
   have k := congrArg flipped e
   rw [reflectTwice18,reflectTwice18] at k
   rw [g s t k]

theorem twelve18 : Nat.card All18 = 12 := by
 obtain ⟨a,b,c,d,h,_,_,best,_,iffBest,_⟩ := global_quarter18
 let u := braid a b c d
 let f : Bool × Label18 → All18 := fun t => ⟨rep18 u t,orbitBest18 best (both18 u t)⟩
 have bij : Function.Bijective f := by
   refine ⟨fun _ _ e=>unique18 h.1 (congrArg Subtype.val e),?_⟩
   rintro ⟨w,hw⟩
   rcases (iffBest w).mp hw with g|g
   · obtain ⟨s,e⟩ := labels18.mp g
     exact ⟨(false,s),Subtype.ext e⟩
   · obtain ⟨s,e⟩ := labels18.mp g
     exact ⟨(true,s),Subtype.ext ((congrArg flipped e).trans (reflectTwice18 w))⟩
 rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card,
   Fintype.card_prod,Fintype.card_bool,Fintype.card_perm,Fintype.card_fin]
 rfl

#print axioms twelve18
end
end LimitPath
