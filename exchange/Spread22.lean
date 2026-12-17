import Bands22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

theorem first_from (S : Fin n→Prop) (t : ℕ) :
    ∃ r : ℕ, t≤r ∧ (∀ x : Fin n, S x → t≤x.val → r≤x.val) ∧
    (r<n → ∃ y, S y ∧ y.val=r) := by
  classical
  let P := fun i : ℕ => t≤i ∧ ∃ y, S y ∧ y.val=i
  by_cases h:∃ i, P i
  · have d:=Nat.find_spec h
    exact ⟨Nat.find h,d.1,fun x g u=>Nat.find_min' h ⟨u,x,g,rfl⟩,fun _=>d.2⟩
  refine ⟨n+t,by omega,?_,fun l=>by omega⟩
  intro x g u
  exact (h ⟨x.val,u,x,g,rfl⟩).elim

def Four (S : Fin n→Prop) (w : ℕ) :=
  ∃ x y z t : Fin n, S x ∧ S y ∧ S z ∧ S t ∧
    x.val+w<y.val ∧ y.val+w<z.val ∧ z.val+w<t.val

theorem greedy (S : Fin n→Prop) (w : ℕ) :
    Four S w ∨ ∃ c, Bands S w c := by
  obtain ⟨i,_,a,u⟩:=first_from S 0
  obtain ⟨j,ij,b,v⟩:=first_from S (i+w+1)
  obtain ⟨k,jk,d,q⟩:=first_from S (j+w+1)
  by_cases h:∃ t, S t ∧ k+w<t.val
  · left
    obtain ⟨t,p,r⟩:=h
    obtain ⟨x,g,xl⟩:=u (by omega)
    obtain ⟨y,f,yl⟩:=v (by omega)
    obtain ⟨z,m,zl⟩:=q (by omega)
    exact ⟨x,y,z,t,g,f,m,p,by omega,by omega,by omega⟩
  push_neg at h
  let c : Fin n→ℕ:=fun x=>if x.val≤i+w then 0 else if x.val≤j+w then 1 else 2
  right
  refine ⟨c,?_,?_,?_⟩
  · intro x _;unfold c;split_ifs <;> omega
  · intro x y _ _ r;unfold c;split_ifs <;> omega
  · intro x y g p eq
    have ax:=a x g (Nat.zero_le _)
    have ay:=a y p (Nat.zero_le _)
    have bx:=b x g
    have byy:=b y p
    have dx:=d x g
    have dy:=d y p
    have hx:=h x g
    have hy:=h y p
    unfold c at eq
    unfold close
    split_ifs at eq <;> omega

theorem four_sites {e a b : Chord n} {p : ℝ} {w : ℕ}
    (opt : Optimal e a b p) (hp:0<p) (hu:p≤1) (hn:7≤n)
    (high : regime n w p) : Four (Site e a b) w := by
  rcases greedy (Site e a b) w with h|⟨c,h⟩
  · exact h
  · exact (no_bands opt hp hu hn high h).elim

#print axioms greedy
#print axioms four_sites
end Reentry.Exchange
