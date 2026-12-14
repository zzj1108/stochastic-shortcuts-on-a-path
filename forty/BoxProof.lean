import GraphModel
import Boxes
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace Packed.Fast
open Finset

def width (r : ℕ) := if r=0 then 0 else if r=1 then 1 else 3
def inside (i r a : Nat) := i+width r<40 ∧ i≤a ∧ a≤i+width r
def fits (l r : Nat) (p e : Edge) := inside p.1 l e.1 ∧ inside p.2 r e.2

def smallMin (f : ℕ → ℕ) (i : ℕ) := min (f i) (f (i+1))
def narrow (f : ℕ → ℕ) (i r : ℕ) :=
  if r == 0 then f i else if r == 1 then smallMin f i else min (smallMin f i) (smallMin f (i+2))
def rowMin (a : Mat) (i r : Nat) : Mat := fun _ y=>narrow (fun x=>a x y) i r
def colMin (a : Mat) (i r : Nat) : Mat := fun x _=>narrow (a x) i r
def box (l r : Nat) (a : Mat) (p : Edge) : Mat := fun i j=>
  min (a i j) (min (colMin a p.1 l i j+1+rowMin a p.2 r i j)
    (colMin a p.2 r i j+1+rowMin a p.1 l i j))

variable {a b : Mat} {l r i j u : Nat} {p q t e f g : Edge}

theorem narrow_le (f : ℕ → ℕ) (i r : ℕ) : narrow f i r ≤ f i := by
  unfold narrow smallMin
  split
  · exact le_rfl
  split
  · exact min_le_left _ _
  exact le_trans (min_le_left _ _) (min_le_left _ _)

theorem narrow_at (f : ℕ → ℕ) (k : inside i r u) : narrow f i r ≤ f u := by
  simp only [inside,width] at k
  simp only [narrow,smallMin,beq_iff_eq]
  by_cases r0 : r=0
  · simp only [r0,if_true] at k ⊢
    rw [show u=i by omega]
  by_cases r1 : r=1
  · simp [r1] at k ⊢
    have c : u=i ∨ u=i+1 := by omega
    rcases c with rfl|rfl <;> simp
  simp only [r0,r1,if_false] at k ⊢
  have c : u=i ∨ u=i+1 ∨ u=i+2 ∨ u=i+2+1 := by omega
  rcases c with rfl|rfl|rfl|rfl <;> simp [min_le_iff]

theorem colExact (h : bounded 40 a) (k : inside i r u) :
    getC (grid a) i r = grid (colMin a i r) := by
  have w := cellBound le_rfl h
  have m : Small a B := fun x y _ _ => (w x y).trans (by decide)
  have s (x : Nat) : Small (fun y _=>a y x) 16384 := fun y _ _ _ => (w y x).trans (by decide)
  have single (x : ℕ) (q : x<40) : col (grid a) x = grid (fun y _=>a y x) := getCol m q
  have double (x : ℕ) (q : x+1<40) : cTwo (grid a) x=grid (colMin a x 1) := by
    change Packed.low (col _ x) (col _ (x+1))=_
    rw [single x (by omega),single (x+1) q,gridLow (s _) (s _)]
    rfl
  have b (x : ℕ) : Small (colMin a x 1) 16384 :=
    fun j t v z=>lt_of_le_of_lt (narrow_le _ _ _) (s x j t v z)
  unfold getC
  have a' := k.1
  split
  · rename_i z
    rw [single i (by omega)]
    apply gridEq;intro x y _ _;simp [colMin,narrow,z]
  split
  · rename_i z
    have zr := beq_iff_eq.mp z
    rw [zr] at a' ⊢
    exact double i (by simp [width] at a';omega)
  · rename_i p q
    simp only [beq_iff_eq] at p q
    simp [width,p,q] at a'
    change Packed.low (cTwo _ i) (cTwo _ (i+2))=_
    rw [double i (by omega),double (i+2) (by omega),gridLow (b _) (b _)]
    apply gridEq;intro x y _ _;simp [colMin,narrow,p,q]

theorem rowExact (h : bounded 40 a) (k : inside i r u) :
    getR (grid a) i r = grid (rowMin a i r) := by
  have w := cellBound le_rfl h
  have m : Small a B := fun x y _ _ => (w x y).trans (by decide)
  have s (x : Nat) : Small (fun _=>a x) 16384 := fun _ y _ _ => (w x y).trans (by decide)
  have single (x : ℕ) (q : x<40) : line (grid a) x = grid (fun _=>a x) := getRow m q
  have double (x : ℕ) (q : x+1<40) : rTwo (grid a) x=grid (rowMin a x 1) := by
    change Packed.low (line _ x) (line _ (x+1))=_
    rw [single x (by omega),single (x+1) q,gridLow (s _) (s _)]
    rfl
  have b (x : ℕ) : Small (rowMin a x 1) 16384 :=
    fun j t v z=>lt_of_le_of_lt (narrow_le _ _ _) (s x j t v z)
  unfold getR
  have a' := k.1
  split
  · rename_i z
    rw [single i (by omega)]
    apply gridEq;intro x y _ _;simp [rowMin,narrow,z]
  split
  · rename_i z
    have zr := beq_iff_eq.mp z
    rw [zr] at a' ⊢
    exact double i (by simp [width] at a';omega)
  · rename_i p q
    simp only [beq_iff_eq] at p q
    simp [width,p,q] at a'
    change Packed.low (rTwo _ i) (rTwo _ (i+2))=_
    rw [double i (by omega),double (i+2) (by omega),gridLow (b _) (b _)]
    apply gridEq;intro x y _ _;simp [rowMin,narrow,p,q]

theorem boxExact (h : bounded 40 a) (k : fits l r p e) :
    step l r (grid a) p = grid (box l r a p) := by
  have m := cellBound le_rfl h
  change Packed.low (grid a)
    (Packed.low (getC (grid a) p.1 l + ones + getR (grid a) p.2 r)
       (getC (grid a) p.2 r + ones + getR (grid a) p.1 l))=_
  rw [colExact h k.1,colExact h k.2,rowExact h k.1,rowExact h k.2,←mul_one ones,←gridConst,
    ←gridAdd,←gridAdd,←gridAdd,←gridAdd]
  have s (x y d c : Nat) : Small (fun i j=>colMin a x d i j+1+rowMin a y c i j) 16384 := by
    intro i j _ _
    dsimp only
    have f : colMin a x d i j ≤ a i x := narrow_le _ _ _
    have g : rowMin a y c i j ≤ a y j := narrow_le _ _ _
    have := m i x;have := m y j;omega
  rw [gridLow (s _ _ _ _) (s _ _ _ _)]
  exact gridLow (fun i j _ _=>(m i j).trans (by decide))
    (fun i j hi hj=>lt_of_le_of_lt (min_le_left _ _) (s p.1 p.2 l r i j hi hj))

theorem boxMetric (h : MetricTable 40 a) (l r : Nat) (p : Edge) :
    MetricTable 40 (box l r a p) := by
  refine ⟨fun i j=> le_trans (min_le_left _ _) (h.bd i j),?_⟩
  intro i j
  have rev (u v y t : ℕ) : colMin a y t u v=rowMin a y t v u := by
    have eq : a u=fun x=>a x u := funext (fun x=>h.symm u x)
    unfold colMin rowMin
    rw [eq]
  unfold box
  rw [h.symm i j,rev i j p.1 l,rev i j p.2 r,rev j i p.1 l,rev j i p.2 r]
  rw [min_comm (_+1+_) (_+1+_)]
  change min _ (min (_+1+_) (_+1+_))=_
  simp only [rowMin]
  congr 2 <;> ring

theorem box_le (h : a≤b) (k : fits l r p e) : box l r a p ≤ update b e := by
  have c (x y v d z : Nat) (w : inside v d z) : colMin a v d x y ≤ b x z := by
    apply le_trans _ (h x z)
    exact narrow_at (a x) w
  have m (x y v d z : Nat) (w : inside v d z) : rowMin a v d x y ≤ b z y := by
    apply le_trans _ (h z y)
    exact narrow_at (fun t=>a t y) w
  intro i j
  exact min_le_min (h i j) (min_le_min
    (Nat.add_le_add (Nat.add_le_add_right (c i j _ _ _ k.1) 1) (m i j _ _ _ k.2))
    (Nat.add_le_add (Nat.add_le_add_right (c i j _ _ _ k.2) 1) (m i j _ _ _ k.1)))

theorem save_le (h : a≤b) (v : MetricTable 40 a) :
    saving 40 b ≤ gain (grid a) := by
  have eq : gain (grid a)=Packed.gain 40 (grid a) := by
    have id : initial 40 % 32767=21320 := by decide +kernel
    unfold Packed.gain;rw [id];rfl
  rw [eq,saved le_rfl v]
  apply Nat.sub_le_sub_left
  exact sum_le_sum fun i _=>sum_le_sum fun j _=>by
    split
    · exact h i j
    · exact le_rfl

theorem encloses (a : fits l r p e) (b : fits l r q f) (c : fits l r t g) :
    let w := score 40 e f g
    let v := upper l r p q t
    w.s≤v.s ∧ w.t≤v.t ∧ w.u≤v.u := by
  have s := first 40
  have d := boxMetric s l r p
  have y := boxMetric s l r q
  have z := boxMetric d l r q
  have le : initD 40 ≤ initD 40 := le_rfl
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
