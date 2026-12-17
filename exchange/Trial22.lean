import Interior22
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
noncomputable section
namespace Reentry.Exchange
open Path Shortcuts Finset
variable {n : ℕ}

open Tail

theorem reverse_sum (m : ℕ) (f : ℕ→ℕ) :
    agg m (fun i=>f (m-1-i))=agg m f := by
  induction m with
  | zero=>rfl
  | succ k ih=>
    rw [shift_sum,agg_next]
    have h : (fun i=>f (k+1-1-(i+1)))=(fun i=>f (k-1-i)):=by
      funext i;congr 1;omega
    rw [h,ih];simp [Nat.add_comm]

theorem core_val (s : ℕ) :
    total [(0,s)] (s+1)=cone s ∧ fromLeft [(0,s)] (s+1)=endRow s ∧
      Tail.row [(0,s)] s=endRow s ∧ part [(0,s)] 0 s=s-1 := by
  refine ⟨?_,?_,?_,?_⟩
  · apply eqwise;intro t ht;apply eqwise;intro i hi
    simp only [part,d];omega
  · unfold fromLeft
    rw [←reverse_sum,agg_next]
    have eq : agg s (fun i=>part [(0,s)] 0 (s+1-1-i))=endRow s := by
      apply eqwise;intro i hi;simp only [part,d];omega
    rw [eq];simp only [part,d];omega
  · apply eqwise;intro i hi;simp only [part,d];omega
  · simp only [part,d];omega

def trial (t l r : ℕ) := total [(l,l+2*t)] (l+(2*t+1+r))

theorem trial_exact (t l r : ℕ) :
    6*trial t l r = t*(t+1)*(2*t+1)+6*((l+r)*t^2+l*r*(2*t-1)) := by
  have h:=extension (es:=[(0,2*t)]) (k:=2*t) (by unfold confined;simp) l r
  obtain ⟨a,b,c,f⟩:=core_val (2*t)
  rw [a,b,c,f,(parity t).1] at h
  have eq:shift l [(0,2*t)]=[(l,l+2*t)]:=by simp [shift,move]
  rw [eq] at h
  unfold trial
  rw [h]
  linarith only [(parity t).2.2.1]

theorem trial_reply {es : Net n} {law : Cases n} {e : Chord n}
    (h : Law es law) (a : reply es law e)
    {m t l r : ℕ} (enough:es.length<m) (room:m*(l+2*t+r)<n) (ht:1≤t) :
    4*(trial t l r:ℝ)≤(n:ℝ)^2*avg law (excess e) := by
  obtain ⟨f,ok,miss,_,g⟩:=insert_block es enough room
    (x:=l) (y:=l+2*t) (by omega) (by omega)
  have d : (trial t l r:ℝ)≤avg law (benefit f) := by
    refine (avg_const h _).ge.trans (avg_mono h.support ?_)
    intro fs sub
    unfold benefit trial
    rw [show l+(2*t+1+r)=l+2*t+r+1 by omega]
    exact_mod_cast g fs sub
  have u : avg law (fun fs=>4*benefit e fs) ≤ avg law (fun fs=>(n:ℝ)^2*excess e fs) := by
    apply avg_mono h.support
    intro fs _
    unfold benefit excess
    exact_mod_cast upper e fs
  rw [avg_scale,avg_scale] at u
  linarith only [d,u,a.2.2 f ok miss]

#print axioms trial_exact
#print axioms trial_reply
end Reentry.Exchange
