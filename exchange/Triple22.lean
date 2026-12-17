import Law22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

variable {p : ℝ} {e a b : Chord n} {s : ℕ}

def iid (a b : Chord n) (p : ℝ) : Cases n :=
  [((1-p)^2,[]),(p*(1-p),[a]),(p*(1-p),[b]),(p^2,[a,b])]

theorem iid_law (a b : Chord n) (hp:0<p) (hu:p≤1) :
    Law [a,b] (iid a b p) := by
  constructor
  · intro z hz
    have v:0≤1-p:=by linarith
    simp only [iid,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp <;> positivity
  · simp only [iid,avg];ring

theorem same_saving {es fs : Net n} (h : ∀ e, e∈es ↔ e∈fs) :
    saving es=saving fs := le_antisymm (mono fun e=>(h e).mp) (mono fun e=>(h e).mpr)

theorem flip3 (a b e : Chord n) : triple e a b=triple a e b := by
  have l : saving [e,a]=saving [a,e] := same_saving (by simp [or_comm])
  have u : saving [e,a,b]=saving [a,e,b] := same_saving (by simp [or_left_comm])
  unfold triple
  rw [l,u]
  congr 1 <;> omega

theorem swap3 (a b e : Chord n) : triple e a b=triple e b a := by
  have l : saving [a,b]=saving [b,a] := same_saving (by simp [or_comm])
  have u : saving [e,a,b]=saving [e,b,a] := same_saving (by simp [or_comm])
  unfold triple
  rw [l,u]
  congr 1 <;> omega

theorem benefit_eq (e : Chord n) (fs : Net n) :
    benefit e fs=(saving (e::fs):ℝ)-saving fs := by
  have h : saving fs≤saving (e::fs):=mono (fun _ u=>List.mem_cons_of_mem _ u)
  simp only [benefit,marginal,Nat.cast_sub h]

theorem exchange_id (e f a b : Chord n) (p : ℝ) :
    (triple f a b).gain p-(triple e a b).gain p=
    p*(avg (iid a b p) (benefit f)-avg (iid a b p) (benefit e)) := by
  simp only [states,iid,avg,benefit_eq]
  ring

def Optimal (e a b : Chord n) (p : ℝ) :=
  legal e a b ∧ Best (feasible n) (triple e a b) p

theorem Optimal.flip (h : Optimal e a b p) : Optimal a e b p := by
  have l:=h.1
  refine ⟨?_,by rw [←flip3];exact h.2⟩
  unfold legal at *
  exact ⟨l.2.1,l.1,l.2.2.1,Ne.symm l.2.2.2.1,l.2.2.2.2.2,l.2.2.2.2.1⟩

theorem Optimal.swap (h : Optimal e a b p) : Optimal e b a p := by
  obtain ⟨⟨i,j,k,l,m,o⟩,t⟩:=h
  exact ⟨⟨i,k,j,o,Ne.symm m,l⟩,by rw [←swap3];exact t⟩

theorem best_reply (h : Optimal e a b p) (hp:0<p) :
    reply [a,b] (iid a b p) e := by
  obtain ⟨⟨i,j,k,l,m,o⟩,t⟩:=h
  refine ⟨i,by simp [l,o],?_⟩
  intro f hf miss
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at miss
  have u:=t.2 (triple f a b) ⟨f,a,b,⟨hf,j,k,miss.1,m,miss.2⟩,rfl⟩
  have g:=sub_nonpos.mpr u
  rw [exchange_id] at g
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right g hp)

theorem optimal_floor (h : Optimal e a b p) (hp:0<p) (hu:p≤1) (hs:2≤s) (room:3*s<n) :
    (cone s:ℝ)≤avg (iid a b p) (benefit e) ∧
    4*(cone s:ℝ)≤(n:ℝ)^2*avg (iid a b p) (excess e) ∧ 4*cone s≤n^2*(span e-1) :=
  reply_floor (iid_law _ _ hp hu) (best_reply h hp) (by simp) room hs

#print axioms exchange_id
#print axioms optimal_floor
end Reentry.Exchange
