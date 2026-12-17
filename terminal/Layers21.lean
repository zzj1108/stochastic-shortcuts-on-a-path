import Path
set_option autoImplicit false
set_option maxHeartbeats 6200000
noncomputable section
namespace Reentry.Terminal
open Path Shortcuts
variable {n : ℕ}

theorem agg_plus (m : ℕ) (f g : ℕ → ℕ) :
    agg m (fun j=>f j+g j)=agg m f+agg m g := by
  induction m with
  | zero => simp [agg]
  | succ m ih => rw [agg_next,agg_next,agg_next,ih];omega

theorem agg_times (m a : ℕ) (f : ℕ → ℕ) :
    agg m (fun j=>a*f j)=a*agg m f := by
  induction m with
  | zero => simp [agg]
  | succ m ih => rw [agg_next,agg_next,ih,Nat.mul_add]

theorem empty_agg (m:ℕ) : agg m (fun _=>0)=0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [agg_next,ih]

theorem transpose_agg (m n : ℕ) (f : ℕ → ℕ → ℕ) :
    agg m (fun i=>agg n (f i))=agg n (fun j=>agg m (fun i=>f i j)) := by
  induction m with
  | zero => exact (empty_agg n).symm
  | succ m ih =>
    rw [agg_next,ih]
    simp_rw [agg_next m]
    rw [agg_plus]

theorem pin (m n : ℕ) :
    agg m (fun i=>if i<n then 1 else 0)=min m n := by
  induction m with
  | zero => simp [agg]
  | succ m ih => rw [agg_next,ih];split <;> omega

def saveAt (e : Chord n) (i j : ℕ) := j-i-dist [e] i j
def layer (e : Chord n) (r : ℕ) :=
  agg n fun j=>agg j fun i=>if r<saveAt e i j then 1 else 0

theorem layers (e : Chord n) : agg n (layer e)=saving [e] := by
  unfold layer
  rw [transpose_agg n n (fun r j=>agg j fun i=>if r<saveAt e i j then 1 else 0)]
  unfold saving
  have eq (j:ℕ) (hj:j<n) : agg n (fun r=>agg j fun i=>if r<saveAt e i j then 1 else 0)
      = agg j (fun i=>j-i-dist [e] i j) := by
    rw [transpose_agg n j (fun r i=>if r<saveAt e i j then 1 else 0)]
    apply congrArg (agg j)
    funext i
    rw [pin,min_eq_right (by unfold saveAt; omega)]
    rfl
  exact le_antisymm (agg_le fun j h=>(eq j h).le) (agg_le fun j h=>(eq j h).ge)

theorem rectangle (e : Chord n) (a : admissible e) {i j r : ℕ} (u : r<saveAt e i j) :
    i < (e.1.val+e.2.val-r)/2 ∧ (e.1.val+e.2.val+r+3)/2 ≤ j := by
  simp only [saveAt,dist] at u
  unfold admissible at a
  omega

theorem rect_count (L R n : ℕ) :
    agg n (fun j=>agg j (fun i=>if i<L ∧ R≤j then 1 else 0))≤L*(n-R) := by
  induction n with
  | zero => simp [agg]
  | succ n ih =>
    rw [agg_next]
    by_cases k:R≤n
    · simp only [k,and_true,pin]
      rw [show n+1-R=(n-R)+1 by omega,Nat.mul_add,Nat.mul_one]
      omega
    · simp only [k,and_false,if_false,empty_agg]
      rw [show n-R=0 by omega,Nat.mul_zero] at ih
      omega

theorem one_layer (e : Chord n) (a : admissible e) (r : ℕ) :
    4*layer e r ≤ (n-1-r)^2 := by
  let L := (e.1.val+e.2.val-r)/2
  let R := (e.1.val+e.2.val+r+3)/2
  have h : layer e r ≤ L*(n-R) := by
    refine le_trans ?_ (rect_count L R n)
    apply agg_le;intro j _;apply agg_le;intro i _
    by_cases u:r<saveAt e i j
    · simp [u, (rectangle e a u).1, (rectangle e a u).2,L,R]
    · simp only [u,if_false,Nat.zero_le]
  by_cases d: L=0 ∨ n≤R
  · rcases d with t|t
    · rw [t,zero_mul] at h;omega
    · rw [Nat.sub_eq_zero_of_le t,Nat.mul_zero] at h;omega
  have l : L+(n-R)≤n-1-r := by unfold L R at *;omega
  have q:=Nat.pow_le_pow_left l 2
  have g : 4*(L*(n-R)) ≤ (L+(n-R))^2 := by
    nlinarith only [sq_nonneg ((L:ℤ)-((n-R:ℕ):ℤ))]
  exact (Nat.mul_le_mul_left 4 h).trans (g.trans q)

theorem squares (n:ℕ) : 6*agg n (fun r=>(n-1-r)^2)=n*(n-1)*(2*n-1) := by
  have shift (m:ℕ) (f : ℕ→ℕ) : agg (m+1) f=f 0+agg m (fun i=>f (i+1)) := by
    induction m with
    | zero => rw [agg_next];simp [agg]
    | succ m ih => rw [agg_next,ih,agg_next m,add_assoc]
  induction n with
  | zero => simp [agg]
  | succ n ih =>
    rw [shift]
    rw [Nat.add_sub_cancel,Nat.sub_zero,show (fun r:ℕ=>(n-(r+1))^2)=(fun r:ℕ=>(n-1-r)^2) from
      funext fun r=>congrArg (fun v:ℕ=>v^2) (by omega : n-(r+1)=n-1-r)]
    cases n with
    | zero => norm_num [agg]
    | succ n =>
      simp only [Nat.add_sub_cancel,show 2*(n+1)-1=2*n+1 by omega,
        show 2*(n+1+1)-1=2*n+3 by omega] at ih ⊢
      linarith only [ih]

theorem single_cap (e : Chord n) (a : admissible e) :
    24*saving [e] ≤ n*(n-1)*(2*n-1) := by
  have h : agg n (fun r=>4*layer e r) ≤ agg n (fun r=>(n-1-r)^2) :=
    agg_le fun r _=>one_layer e a r
  rw [agg_times,layers] at h
  linarith only [h,squares n]

theorem path_single {v : Profile} (f : feasible n v) :
    8*v.s ≤ n*(n-1)*(2*n-1) := by
  obtain ⟨e,g,h,⟨a,b,c,_⟩,rfl⟩:=f
  simp only [triple]
  linarith only [single_cap e a,single_cap g b,single_cap h c]

#print axioms rectangle
#print axioms one_layer
#print axioms single_cap
#print axioms path_single
end Reentry.Terminal
