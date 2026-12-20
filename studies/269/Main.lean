import Std
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Charts
abbrev K := Fin 7
def Normal (f : K → K) : Prop :=
  f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)
def Line (f g : K → K) : Prop := ∃ a b : K, ∀ t, g t = a*f t+b
theorem fixed : ∀ a b : K, a ≠ 1 → (∀ y : K, y ≠ a*y+b) → False := by unfold K;decide +kernel
theorem moves : ∀ x : K, x+1 ≠ x := by unfold K;decide +kernel
theorem identities : ∀ a b : K, a*0+b=b ∧ a*1+0=a ∧ 1*a+b=a+b := by unfold K;decide +kernel
theorem normalize {f : K → K} (n : Normal f) (h : Line f (fun t => f (t+1))) :
    ∀ t, f t=t := by
  obtain ⟨a,b,r⟩ := h
  change ∀ t, f (t+1)=a*f t+b at r
  have u : a=1 := by
    by_cases w : a=1
    · exact w
    exfalso
    apply fixed a b w
    intro y hy
    obtain ⟨x,hx⟩ := n.2.2.2 y
    have e : f (x+1)=f x := by rw [r,hx,←hy]
    exact False.elim (moves x (n.2.2.1 _ _ e))
  have v : b=1 := by
    have d := r 0
    rw [n.1,(identities a b).1] at d
    exact d.symm.trans n.2.1
  have step (t : K) : f (t+1) = f t + 1 := by
    rw [r,u,v,(identities (f t) 1).2.2]
  have go (x : K) (h : f x=x) : f (x+1)=x+1 := (step x).trans (by rw [h])
  have a1 : f 1=1 := n.2.1
  have a2 : f 2=2 := go 1 a1
  have a3 : f 3=3 := go 2 a2
  have a4 : f 4=4 := go 3 a3
  have a5 : f 5=5 := go 4 a4
  have a6 : f 6=6 := go 5 a5
  intro t
  have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 := (by decide +kernel : ∀ t : Fin 7, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6) t
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact n.1
  all_goals assumption

theorem sync {f g s : K → K} (nf : Normal f) (ng : Normal g) (ns : Normal s)
    (diag : Line f (fun t => g (s t)))
    (shiftX : Line (fun t => g (s t)) (fun t => f (t+1)))
    (shiftY : Line f (fun t => g (s t+1))) :
    (∀ t, f t=t) ∧ (∀ t, g t=t) ∧ (∀ t, s t=t) := by
  obtain ⟨a,b,h⟩ := diag
  change ∀ t, g (s t)=a*f t+b at h
  have b0 := h 0
  rw [ns.1,ng.1,nf.1,(identities a b).1] at b0
  subst b
  have a1 := h 1
  rw [ns.2.1,ng.2.1,nf.2.1,(identities a 0).2.1] at a1
  subst a
  have eq (t : K) : g (s t) = f t := by
    rw [h,(identities (f t) 0).2.2];exact (by decide +kernel : ∀ z : Fin 7, z+0=z) _
  have fx := normalize nf (by
    obtain ⟨c,d,k⟩ := shiftX
    change ∀ t, f (t+1)=c*g (s t)+d at k
    exact ⟨c,d,fun t => by dsimp only;rw [k,eq]⟩)
  have gy := normalize ng (by
    obtain ⟨c,d,k⟩ := shiftY
    change ∀ t, g (s t+1)=c*f t+d at k
    refine ⟨c,d,?_⟩
    intro x
    obtain ⟨t,rfl⟩ := ns.2.2.2 x
    dsimp only;rw [k,eq])
  exact ⟨fx,gy,fun t => by rw [←gy (s t),eq,fx]⟩
#print axioms sync
end Charts
namespace Boundary
theorem spreadTrace (k n : Nat) (cap : k ≤ 8)
    (slice : 49+8=49+k+7*n) : k=1 ∨ k=8 := by omega
theorem shared (k n : Nat) (cap : k ≤ 8) (pair : 2≤k)
    (slice : 49+8=49+k+7*n) : k=8 := by
  have := spreadTrace k n cap slice
  omega
theorem count (P c : Nat) (form : P=1+7*(21+c)) (cases : c=0 ∨ c=36) :
    P=148 ∨ P=400 := by omega
#print axioms shared
#print axioms count
end Boundary
