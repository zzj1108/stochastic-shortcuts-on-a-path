import GraphModel
import Boxes
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace Packed.Fast
open Finset

def tip (i r : Nat) := if r==0 then i else i+1
def inside (i r a : Nat) := i<26 ∧ tip i r<26 ∧ (a=i ∨ a=tip i r)
def fits (l r : Nat) (p e : Edge) := inside p.1 l e.1 ∧ inside p.2 r e.2

def rowMin (a : Mat) (i r : Nat) : Mat := fun _ y=>min (a i y) (a (tip i r) y)
def colMin (a : Mat) (i r : Nat) : Mat := fun x _=>min (a x i) (a x (tip i r))
def box (l r : Nat) (a : Mat) (p : Edge) : Mat := fun i j=>
  min (a i j) (min (colMin a p.1 l i j+1+rowMin a p.2 r i j)
    (colMin a p.2 r i j+1+rowMin a p.1 l i j))

variable {a b : Mat} {l r i j u : Nat} {p q t e f g : Edge}

theorem rowExact (h : bounded 26 a) (k : inside i r u) :
    getR (grid a) i r = grid (rowMin a i r) := by
  have w := cellBound le_rfl h
  have m : Small a B := fun x y _ _ => (w x y).trans (by decide)
  have s (x : Nat) : Small (fun _=>a x) 4096 := fun _ y _ _ => (w x y).trans (by decide)
  unfold getR
  split
  · rename_i z
    change Packed.line _ i=_
    rw [getRow m k.1]
    apply gridEq;intro x y _ _;simp [rowMin,tip,z]
  · rename_i z
    have eq : tip i r=i+1 := by simp [tip,z]
    change Packed.low (Packed.line _ i) (Packed.line _ (i+1))=_
    rw [←eq,getRow m k.1,getRow m k.2.1,gridLow (s _) (s _)]
    rfl

theorem colExact (h : bounded 26 a) (k : inside i r u) :
    getC (grid a) i r = grid (colMin a i r) := by
  have w := cellBound le_rfl h
  have m : Small a B := fun x y _ _ => (w x y).trans (by decide)
  have s (x : Nat) : Small (fun y _=>a y x) 4096 := fun y _ _ _ => (w y x).trans (by decide)
  unfold getC
  split
  · rename_i z
    change Packed.col _ i=_
    rw [getCol m k.1]
    apply gridEq;intro x y _ _;simp [colMin,tip,z]
  · rename_i z
    have eq : tip i r=i+1 := by simp [tip,z]
    change Packed.low (Packed.col _ i) (Packed.col _ (i+1))=_
    rw [←eq,getCol m k.1,getCol m k.2.1,gridLow (s _) (s _)]
    rfl

theorem boxExact (h : bounded 26 a) (k : fits l r p e) :
    step l r (grid a) p = grid (box l r a p) := by
  have m := cellBound le_rfl h
  change Packed.low (grid a)
    (Packed.low (getC (grid a) p.1 l + ones + getR (grid a) p.2 r)
       (getC (grid a) p.2 r + ones + getR (grid a) p.1 l))=_
  rw [colExact h k.1,colExact h k.2,rowExact h k.1,rowExact h k.2,←mul_one ones,←gridConst,
    ←gridAdd,←gridAdd,←gridAdd,←gridAdd]
  have s (x y d c : Nat) : Small (fun i j=>colMin a x d i j+1+rowMin a y c i j) 4096 := by
    intro i j _ _;simp only [colMin,rowMin];have := m i x;have := m y j;omega
  rw [gridLow (s _ _ _ _) (s _ _ _ _)]
  exact gridLow (fun i j _ _=>(m i j).trans (by decide))
    (fun i j hi hj=>lt_of_le_of_lt (min_le_left _ _) (s p.1 p.2 l r i j hi hj))

theorem boxMetric (h : MetricTable 26 a) (l r : Nat) (p : Edge) :
    MetricTable 26 (box l r a p) := by
  refine ⟨fun i j=> le_trans (min_le_left _ _) (h.bd i j),?_⟩
  intro i j
  unfold box colMin rowMin
  rw [h.symm i j,h.symm i p.1,h.symm i p.2,h.symm i (tip p.1 l),h.symm i (tip p.2 r),
    h.symm j p.1,h.symm j p.2,h.symm j (tip p.1 l),h.symm j (tip p.2 r)]
  rw [min_comm (_+1+_) (_+1+_)]
  congr 2 <;> ring

theorem box_le (h : a≤b) (k : fits l r p e) : box l r a p ≤ update b e := by
  have c (x y v d z : Nat) (w : inside v d z) : colMin a v d x y ≤ b x z := by
    apply le_trans _ (h x z)
    rcases w.2.2 with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have m (x y v d z : Nat) (w : inside v d z) : rowMin a v d x y ≤ b z y := by
    apply le_trans _ (h z y)
    rcases w.2.2 with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  intro i j
  exact min_le_min (h i j) (min_le_min
    (Nat.add_le_add (Nat.add_le_add_right (c i j _ _ _ k.1) 1) (m i j _ _ _ k.2))
    (Nat.add_le_add (Nat.add_le_add_right (c i j _ _ _ k.2) 1) (m i j _ _ _ k.1)))

theorem save_le (h : a≤b) (v : MetricTable 26 a) :
    saving 26 b ≤ gain (grid a) := by
  have eq : gain (grid a)=Packed.gain 26 (grid a) := by
    have id : initial 26 % 8191=5850 := by decide +kernel
    unfold Packed.gain;rw [id];rfl
  rw [eq,saved le_rfl v]
  apply Nat.sub_le_sub_left
  exact sum_le_sum fun i _=>sum_le_sum fun j _=>by
    split
    · exact h i j
    · exact le_rfl

theorem encloses (a : fits l r p e) (b : fits l r q f) (c : fits l r t g) :
    let w := score 26 e f g
    let v := upper l r p q t
    w.s≤v.s ∧ w.t≤v.t ∧ w.u≤v.u := by
  have s := first 26
  have d := boxMetric s l r p
  have y := boxMetric s l r q
  have z := boxMetric d l r q
  have le : initD 26 ≤ initD 26 := le_rfl
  have u := box_le le a
  have v := box_le le b
  have w := box_le u b
  simp only [score,upper,triple,two,one,initial,boxExact s.bd a,boxExact s.bd b,boxExact s.bd c,
    boxExact d.bd b,boxExact d.bd c,boxExact y.bd c,boxExact z.bd c]
  exact ⟨Nat.add_le_add (Nat.add_le_add (save_le u d) (save_le v y))
      (save_le (box_le le c) (boxMetric s l r t)),
    Nat.add_le_add (Nat.add_le_add (save_le w z) (save_le (box_le u c) (boxMetric d l r t)))
      (save_le (box_le v c) (boxMetric y l r t)),
    save_le (box_le w c) (boxMetric z l r t)⟩

#print axioms encloses
end Packed.Fast
