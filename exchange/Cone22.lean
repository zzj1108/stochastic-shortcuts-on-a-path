import Blocks22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

/-- Exact saving within an isometric interval closed by a unit edge. -/
def stripe (s t : ℕ) := agg t (fun i=>2*t-s-1-2*i)
def cone (s : ℕ) := agg (s+1) (stripe s)
def endRow (s : ℕ) := agg s (fun i=>s-1-2*i)

theorem shift_sum (f : ℕ→ℕ) (m : ℕ) :
    agg (m+1) f=f 0+agg m (fun i=>f (i+1)) := by
  have h:=Tail.add f 1 m
  rw [Nat.add_comm] at h
  rw [h,agg_next]
  simp [agg,Nat.add_comm]

theorem row_step (s : ℕ) : endRow (s+2)=endRow s+(s+1) := by
  unfold endRow
  rw [shift_sum,agg_next]
  have eq : (fun i=>s+2-1-2*(i+1))=(fun i=>s-1-2*i) := by funext i;omega
  rw [eq]
  omega

theorem cone_step (s : ℕ) : cone (s+2)=cone s+endRow (s+2) := by
  unfold cone
  have last : stripe (s+2) (s+2)=endRow (s+2) := by
    apply Tail.eqwise;intro i hi;omega
  have zero : stripe (s+2) 0=0 := by simp [stripe,agg]
  have d : (fun j=>stripe (s+2) (j+1))=stripe s := by
    funext j
    unfold stripe
    rw [agg_next]
    have eq : (fun i=>2*(j+1)-(s+2)-1-2*i)=(fun i=>2*j-s-1-2*i) := by funext i;omega
    rw [eq]
    omega
  rw [agg_next,last,shift_sum,zero,d,Nat.zero_add]

theorem parity (m : ℕ) :
    endRow (2*m)=m^2 ∧ endRow (2*m+1)=m*(m+1) ∧
    6*cone (2*m)=m*(m+1)*(2*m+1) ∧ 3*cone (2*m+1)=m*(m+1)*(m+2) := by
  induction m with
  | zero=>decide
  | succ m ih=>
    obtain ⟨a,b,c,d⟩:=ih
    rw [show 2*(m+1)=2*m+2 by ring,show 2*m+2+1=2*m+1+2 by ring,
        cone_step,cone_step,row_step,row_step,a,b]
    refine ⟨by ring,by ring,?_,?_⟩ <;> linarith only [c,d]

theorem cubic_floor {s : ℕ} (hs:2≤s) : s^3<24*cone s := by
  let m:=s/2
  have j:1≤m:=by unfold m;omega
  obtain ⟨_,_,a,b⟩:=parity m
  have k : s=2*m ∨ s=2*m+1:=by unfold m;omega
  rcases k with t|t <;> rw [t] <;> nlinarith

#print axioms parity
#print axioms cubic_floor
end Reentry.Exchange
