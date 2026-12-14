import Distance
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Packed
open Finset

open Shortcuts
variable {a : Mat} {e f g : Edge} {n : Nat}

def cost (a : Mat) := ∑ i ∈ range 40, ∑ j ∈ range 40, if i<j then a i j else 0
def saving (n : Nat) (a : Mat) := cost (initD n)-cost a
structure MetricTable (n : Nat) (a : Mat) : Prop where
  bd : bounded n a
  symm : ∀ i j, a i j=a j i

theorem MetricTable.sum (h : MetricTable n a) : total a=cost a+cost a := by
  unfold total cost
  conv_rhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with p|p|p
  · simp [p,not_lt.mpr p.le]
  · subst j
    have b := h.bd i i
    simpa [initD] using b
  · simp [p,not_lt.mpr p.le,h.symm i j]

theorem first (n : Nat) : MetricTable n (initD n) := by
  refine ⟨baseBd n,?_⟩;intro i j
  unfold initD;split <;> split <;> omega

theorem MetricTable.next (h : MetricTable n a) (e : Edge) : MetricTable n (update a e) := by
  refine ⟨updated h.bd,?_⟩
  intro i j
  unfold update
  rw [h.symm i j,h.symm i e.1,h.symm i e.2,h.symm e.1 j,h.symm e.2 j];omega

theorem saved (hn : n≤40) (h : MetricTable n a) : gain n (grid a)=saving n a := by
  unfold gain initial saving
  rw [rem_exact hn (baseBd n),rem_exact hn h.bd,h.sum,(first n).sum];omega

def baseEdge (e : Edge) (v : ok n e) : Chord n :=
  (⟨e.1,by unfold ok at v;omega⟩,⟨e.2,v.2⟩)
def relation (n : Nat) : List Edge → Fin n → Fin n → Prop
  | [] => PathAdj
  | e::es => fun x y=> relation n es x y ∨
      (x.val=e.1 ∧ y.val=e.2) ∨ (x.val=e.2 ∧ y.val=e.1)
def table (n : Nat) : List Edge → Mat
  | [] => initD n
  | e::es => update (table n es) e

theorem graph_exact (n : Nat) (es : List Edge) (v : ∀ e∈es, ok n e) :
    ExactMetric (relation n es) (fun x y=>table n es x.val y.val) := by
  induction es with
  | nil =>
    have eq : (fun x y : Fin n=>table n [] x.val y.val)=pathDist := by
      funext x y;simp [table,initD,x.isLt,y.isLt,pathDist]
    rw [eq];exact pathExact n
  | cons e es ih =>
    have l := v e (by simp)
    let c := baseEdge e l
    have h := insertExact (ih (fun g a=>v g (by simp [a]))) c.1 c.2
    have eq : relation n (e::es)=addEdge (relation n es) c.1 c.2 := by
      funext x y
      simp only [relation,addEdge,Fin.ext_iff,c,baseEdge]
    rw [eq];exact h

theorem cost_on_path (hn : n≤40) (h : bounded n a) :
    cost a = ∑ i∈range n, ∑ j∈range n, if i<j then a i j else 0 := by
  have z (i j : Nat) (p : n≤i ∨ n≤j) : a i j=0 := by
    have w := h i j;unfold initD at w;split at w <;> omega
  unfold cost
  symm
  trans ∑ i∈range n, ∑ j∈range 40, if i<j then a i j else 0
  · apply sum_congr rfl;intro i _
    apply sum_subset (range_mono hn)
    intro j _ hj
    rw [mem_range] at hj;simp [z i j (Or.inr (by omega))]
  · apply sum_subset (range_mono hn)
    intro i _ hi
    rw [mem_range] at hi
    exact sum_eq_zero fun j _=>by simp [z i j (Or.inl (by omega))]

def score (n : Nat) (e f g : Edge) : P :=
  let a := update (initD n) e
  let b := update (initD n) f
  let c := update (initD n) g
  ⟨saving n a + saving n b + saving n c,
    saving n (update a f) + saving n (update a g) + saving n (update b g),
    saving n (update (update a f) g)⟩

theorem packed_score (hn : n≤40) (u : ok n e) (v : ok n f) (w : ok n g) :
    profile n e f g=score n e f g := by
  have h := first n
  unfold profile two one initial
  rw [exactUpdate hn h.bd u,exactUpdate hn h.bd v,exactUpdate hn h.bd w,
    exactUpdate hn (h.next e).bd v,exactUpdate hn (h.next e).bd w,
    exactUpdate hn (h.next f).bd w,exactUpdate hn ((h.next e).next f).bd w]
  rw [saved hn (h.next e),saved hn (h.next f),saved hn (h.next g),
    saved hn ((h.next e).next f),saved hn ((h.next e).next g),
    saved hn ((h.next f).next g),saved hn (((h.next e).next f).next g)]
  rfl
#print axioms graph_exact
#print axioms cost_on_path
#print axioms packed_score
end Packed
