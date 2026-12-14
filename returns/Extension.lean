import Path
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

namespace Tail
open Shortcuts Path
abbrev Edge := ℕ × ℕ
abbrev Raw := List Edge
def dropEnds {n : ℕ} (e : Chord n) : Edge := (e.1.val,e.2.val)
def move (L : ℕ) (e : Edge) : Edge := (L+e.1,L+e.2)
def shift (L : ℕ) (es : Raw) := es.map (move L)
def confined (es : Raw) (k : ℕ) := ∀ e∈es, e.1≤k ∧ e.2≤k
def d : Raw → ℕ → ℕ → ℕ
  | [] => fun i j=>i-j+(j-i)
  | e::es => fun i j =>
    let f := d es
    min (f i j) (min (f i e.1+1+f e.2 j) (f i e.2+1+f e.1 j))
def part (es : Raw) (i j : ℕ) := j-i-d es i j
def row (es : Raw) (j : ℕ) := agg j (fun i=>part es i j)
def total (es : Raw) (n : ℕ) := agg n (row es)
def fromLeft (es : Raw) (n : ℕ) := agg n (part es 0)

theorem drop_dist {n : ℕ} (es : Net n) : dist es=d (es.map dropEnds) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    funext i j
    simp only [List.map_cons,dist,ih,d,dropEnds]

theorem drop_saving {n : ℕ} (es : Net n) : saving es=total (es.map dropEnds) n := by
  unfold saving total row part
  rw [drop_dist]

theorem add (f : ℕ → ℕ) (l r : ℕ) :
    agg (l+r) f=agg l f+agg r (fun i => f (l+i)) := by
  induction r with
  | zero => simp [agg]
  | succ r ih =>
    rw [←Nat.add_assoc,agg_next,ih,agg_next,Nat.add_assoc]

theorem eqwise {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i, i<n → f i=g i) : agg n f=agg n g :=
  le_antisymm (agg_le (fun i j=>(h i j).le)) (agg_le (fun i j=>(h i j).ge))

theorem const {f : ℕ → ℕ} {n c : ℕ} (h : ∀ i, i<n → f i=c) : agg n f=n*c := by
  induction n with
  | zero => simp [agg]
  | succ n ih =>
    rw [agg_next,ih (fun i d=>h i (by omega)),h n (by omega),Nat.succ_mul]

theorem lin (f g : ℕ → ℕ) (n a : ℕ) :
    agg n (fun i=>a*f i+g i)=a*agg n f+agg n g := by
  induction n with
  | zero => simp [agg]
  | succ n ih =>
    rw [agg_next,ih,agg_next,agg_next];ring

theorem shifted (L : ℕ) (es : Raw) (i j : ℕ) :
    d (shift L es) (L+i) (L+j)=d es i j := by
  induction es generalizing i j with
  | nil => simp [shift,d];omega
  | cons e es ih =>
    rw [show shift L (e::es)=move L e::shift L es by rfl]
    simp only [d,move,ih]

theorem prefix_dist (L : ℕ) (es : Raw) (i j : ℕ) (hi : i≤L) :
    d (shift L es) i (L+j)=L-i+d es 0 j := by
  induction es generalizing j with
  | nil => simp only [shift,List.map_nil,d];omega
  | cons e es ih =>
    rw [show shift L (e::es)=move L e::shift L es by rfl]
    simp only [d,move,ih,shifted]
    omega

theorem before (L : ℕ) (es : Raw) (i j : ℕ) (h : i≤j) (k : j≤L) :
    d (shift L es) i j=j-i := by
  induction es with
  | nil => simp only [shift,List.map_nil,d];omega
  | cons e es ih =>
    rw [show shift L (e::es)=move L e::shift L es by rfl]
    simp only [d,move,ih,prefix_dist L es i _ (h.trans k)]
    omega

theorem prefix_row (L : ℕ) (es : Raw) (j : ℕ) :
    row (shift L es) (L+j)=L*part es 0 j+row es j := by
  unfold row
  rw [add]
  apply congrArg₂ Nat.add
  · apply const;intro i hi
    unfold part;rw [prefix_dist L es i j hi.le];omega
  · apply eqwise;intro i _
    unfold part;rw [shifted];omega

theorem prefix_total (L : ℕ) (es : Raw) (n : ℕ) :
    total (shift L es) (L+n)=L*fromLeft es n+total es n := by
  unfold total fromLeft
  rw [add,←lin]
  have z : agg L (row (shift L es))=0 := by
    rw [show 0=L*0 by simp]
    apply const;intro j hj;unfold row
    rw [show 0=j*0 by simp]
    apply const;intro i hi
    unfold part;rw [before L es i j hi.le hj.le];omega
  rw [z,zero_add]
  apply eqwise;intro i _;exact prefix_row L es i

variable {es : Raw} {k : ℕ}
theorem suffix_dist (h : confined es k) (r i : ℕ) (hi : i≤k) :
    d es i (k+r)=d es i k+r := by
  induction es generalizing i with
  | nil => simp only [d]; omega
  | cons e es ih =>
    obtain ⟨a,b⟩ := h e (by simp)
    have hh : confined es k := fun u hu=>h u (List.mem_cons_of_mem _ hu)
    simp only [d,ih hh i hi,ih hh e.1 a,ih hh e.2 b]
    omega

theorem after (h : confined es k) (i j : ℕ) (hi : k≤i) (hj : i≤j) :
    d es i j=j-i := by
  induction es with
  | nil => simp only [d];omega
  | cons e es ih =>
    obtain ⟨a,b⟩ := h e (by simp)
    have hh : confined es k := fun u hu=>h u (List.mem_cons_of_mem _ hu)
    have aux (x : ℕ) (hx : x≤k) : d es x j=d es x k+(j-k) := by
      simpa only [Nat.add_sub_of_le (hi.trans hj)] using suffix_dist hh (j-k) x hx
    simp only [d,ih hh,aux _ a,aux _ b];omega

theorem suffix_row (h : confined es k) (r : ℕ) : row es (k+r)=row es k := by
  unfold row;rw [add]
  have z : agg r (fun i=>part es (k+i) (k+r))=0 := by
    rw [show 0=r*0 by simp];apply const;intro i hi
    unfold part;rw [after h (k+i) (k+r) (by omega) (by omega)];omega
  rw [z,add_zero];apply eqwise;intro i hi
  unfold part;rw [suffix_dist h r i hi.le];omega

theorem extension (h : confined es k) (L R : ℕ) :
    total (shift L es) (L+(k+1+R)) =
      total es (k+1)+L*fromLeft es (k+1)+R*row es k+L*R*part es 0 k := by
  rw [prefix_total]
  unfold total fromLeft
  rw [add (part es 0) (k+1) R,add (row es) (k+1) R]
  have z : agg R (fun i=>row es (k+1+i))=R*row es k := by
    apply const;intro i _
    rw [Nat.add_assoc,suffix_row h]
  have w : agg R (fun i=>part es 0 (k+1+i))=R*part es 0 k := by
    apply const;intro i _
    unfold part;rw [Nat.add_assoc,suffix_dist h (1+i) 0 (by omega)];omega
  rw [z,w];ring

#print axioms drop_saving
#print axioms extension
end Tail
end Reentry
