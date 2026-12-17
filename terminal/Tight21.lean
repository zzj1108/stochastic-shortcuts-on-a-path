import Ceiling21
set_option autoImplicit false
set_option maxHeartbeats 5500000
noncomputable section
namespace Reentry.Terminal

theorem round_three (k : ℕ) :
    3*((k*(k+1)+2)/3) ≤ k*(k+1)+1 := by
  obtain ⟨m,h⟩ : ∃ m:ℕ, k=3*m ∨ k=3*m+1 ∨ k=3*m+2 :=
    ⟨k/3,by omega⟩
  rcases h with rfl|rfl|rfl
  · have t : 3*m*(3*m+1)=3*(m*(3*m+1)):=by ring
    omega
  · have t : (3*m+1)*(3*m+1+1)=3*(3*m^2+3*m)+2:=by ring
    omega
  · have t : (3*m+2)*(3*m+2+1)=3*((3*m+2)*(m+1)):=by ring
    omega

theorem extra {H k:ℕ} (h : (k+1)*(k+2)+2≤3*H) : k*(k+1)+2*k+5≤3*H := by
  have m:(k^2)%3=0 ∨ (k^2)%3=1 := by
    obtain ⟨q,d⟩ : ∃ q:ℕ, k=3*q ∨ k=3*q+1 ∨ k=3*q+2 := ⟨k/3,by omega⟩
    rcases d with rfl|rfl|rfl
    · rw [show (3*q)^2=3*(3*q^2) by ring]; omega
    · rw [show (3*q+1)^2=3*(3*q^2+2*q)+1 by ring];omega
    · rw [show (3*q+2)^2=3*(3*q^2+4*q+1)+1 by ring];omega
  have j:k^2+3*k+4≤3*H:=by linarith only [h]
  have g:k^2+3*k+5≤3*H:= by omega
  linarith only [g]

theorem share (t:ℕ) : t=t/3+(t+1)/3+(t+2)/3 := by
  have h:t=3*(t/3) ∨ t=3*(t/3)+1 ∨ t=3*(t/3)+2 := by omega
  rcases h with h|h|h <;> omega

def Contest (v w : Profile) (q : Profile) := q=v ∨ q=w

theorem realize {H k : ℕ} (kp : 1≤k) (h : (k+1)*(k+2)+2 ≤ 3*H) :
    ∃ v w, Table H v ∧ Table H w ∧
    ∀ x : ℝ, gap v w x=(x-k)*(x-(k+1)) := by
  let a := (k*(k+1)+2)/3
  let s := 3*a-k*(k+1)
  let t := 3*a+2*k+1
  have r : 3*a ≤ k*(k+1)+1 := round_three k
  have hp : 2≤k*(k+1) := by nlinarith
  have b : k*(k+1)+2*k+5 ≤ 3*H := extra h
  have c : t+3≤3*H := by unfold t a; omega
  have d : 1≤a := by unfold a;omega
  have e : s≤1 := by unfold s;omega
  have f : 3≤t := by unfold t;omega
  have j : 3*a=s+k*(k+1) := by unfold s a;omega
  refine ⟨⟨3*a,3*a,H⟩,⟨s,t,H-1⟩,?_,?_,?_⟩
  · have g:a≤H:=by unfold t at c;omega
    refine ⟨a,a,a,a,a,a,?_⟩
    dsimp
    omega
  · refine ⟨s,0,0,t/3,(t+1)/3,(t+2)/3,by simp,share t,?_⟩
    dsimp
    omega
  · intro x
    have z : (3:ℝ)*a=s+(k:ℝ)*(k+1) := by exact_mod_cast j
    have m : (H:ℝ)=(↑(H-1):ℝ)+1 := by exact_mod_cast (show H=H-1+1 by omega)
    have tt : (t:ℝ)=3*a+2*k+1 := by unfold t; push_cast; rfl
    simp only [gap,A,B,C,Int.cast_sub,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,Int.cast_mul,Int.cast_ofNat]
    rw [m,tt]
    linarith only [z]

theorem boundary {H k : ℕ} (kp : 1≤k) :
    (∃ v w x y z, Table H v ∧ Table H w ∧ (k:ℝ)≤x ∧ Return v w x y z ∧
      Win (Contest v w) v x ∧ Win (Contest v w) v z) ↔ (k+1)*(k+2)+2≤3*H := by
  constructor
  · rintro ⟨v,w,x,y,z,h,j,l,r,_⟩
    exact base_cap h j r l
  · intro h
    obtain ⟨v,w,u,b,d⟩:=realize kp h
    have h0 : 0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
    have s : score w k≤score v k := by
      rw [← sub_nonneg,← diff,d];simp
    have t : score w ((k:ℝ)+1)≤score v ((k:ℝ)+1) := by
      rw [← sub_nonneg,← diff,d];simp
    have j : score v ((k:ℝ)+1/2)<score w ((k:ℝ)+1/2) := by
      rw [← sub_neg,← diff,d]
      linarith
    have opt (r : ℝ) (l : score w r≤score v r) : Win (Contest v w) v r := by
      refine ⟨Or.inl rfl,?_⟩
      rintro _ (rfl|rfl)
      · exact le_rfl
      · exact l
    exact ⟨v,w,k,(k:ℝ)+1/2,(k:ℝ)+1,u,b,le_rfl,
      ⟨h0,by linarith,by linarith,s,j,t⟩,opt _ s,opt _ t⟩

theorem last_integer {H k : ℕ} (kp : 1≤k)
    (h : (k+1)*(k+2)+2 ≤ 3*H) (j : 3*H < (k+2)*(k+3)+2) :
    (∃ v w y z, Table H v ∧ Table H w ∧ Return v w k y z) ∧
    ∀ v w x y z, Table H v → Table H w → Return v w x y z → x≤k := by
  refine ⟨?_,fun v w x y z g f r => le_of_not_gt fun e=>not_le.mpr j (strict_cap g f r e)⟩
  obtain ⟨v,w,x,y,z,g,f,a,b,_⟩ := (boundary kp).mpr h
  have d : x≤k:=le_of_not_gt fun e=>not_le.mpr j (strict_cap g f b e)
  rw [le_antisymm d a] at b
  exact ⟨v,w,y,z,g,f,b⟩

#print axioms realize
#print axioms boundary
#print axioms last_integer
end Reentry.Terminal
