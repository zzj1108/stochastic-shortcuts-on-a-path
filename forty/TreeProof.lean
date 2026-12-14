import Tree
import BoxProof
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
set_option autoImplicit false
namespace Packed.Fast
variable {l r i j k m : ℕ} {a b c e f g : Edge}

def bounds (p : P) := weigh p 100 625 < 5685221 ∧
  weigh p 36 81 < 1252485 ∧ weigh p 68 225 < 2663861

theorem weigh_eq (p : P) (x y : ℕ) : weigh p x y=16*p.s+x*p.t+y*p.u := rfl

theorem tested (h : fits l r a e) (q : fits l r b f) (p : fits l r c g)
    (ok : test (upper l r a b c)=true) : bounds (score 40 e f g) := by
  obtain ⟨s,t,u⟩ := encloses h q p
  simp only [test,Bool.and_eq_true,Nat.blt_eq,weigh_eq] at ok
  simp only [bounds,weigh_eq]
  omega

theorem descend {s : Edge → List Edge} {fn : Edge → Edge → Edge → Bool}
    (h : children s fn a b c = true) (d : e∈s a) (y : f∈s b) (z : g∈s c) :
    fn e f g=true :=
  List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h e d) f y) g z

def four (x : ℕ) := 4*(x/4)
def pairStart (x : ℕ) := 2*(x/2)
def row4 (e : Edge) : Edge := (pairStart e.1,four e.2)
def cells (e : Edge) : Edge := (pairStart e.1,pairStart e.2)
def row2 (e : Edge) : Edge := (e.1,pairStart e.2)

theorem base_key (u : ok 40 e) : base (key e)=(four e.1,four e.2) := by
  unfold ok at u
  unfold key base four
  apply Prod.ext <;> dsimp <;> omega

theorem range_key (u : ok 40 e) (h : i≤key e) : key e ∈ choices i := by
  unfold ok at u
  simp [choices,h]
  unfold key
  repeat' apply And.intro
  all_goals omega

theorem ranges (u : ok 40 e) :
    fits 2 2 (base (key e)) e ∧ fits 1 2 (row4 e) e ∧ fits 1 1 (cells e) e ∧
    fits 0 1 (row2 e) e ∧ fits 0 0 e e ∧
    row4 e ∈ left 2 (base (key e)) ∧ cells e ∈ right 2 (row4 e) ∧
    row2 e ∈ left 1 (cells e) ∧ e ∈ right 1 (row2 e) := by
  rw [base_key u]
  have add (x y : ℕ) : Nat.add x y=x+y := rfl
  rcases e with ⟨a,b⟩
  simp [ok] at u
  simp [fits,width,inside,row4,row2,cells,right,left,four,pairStart,add]
  repeat' apply And.intro
  all_goals omega

def complete := ∀ i ∈ choices 0, (choices i).all (fun j => (tails i j).all (run i j))=true
def nearSide (e f g : Edge) := rank (key e)+rank (key f)+rank (key g) ≤ 27

theorem sorted_key (u : ok 40 e) (v : ok 40 f) (h : idx e < idx f) : key e ≤ key f := by
  unfold idx at h;unfold ok at u v;omega

theorem coverage (all : complete) (u : ok 40 e) (v : ok 40 f) (w : ok 40 g)
    (p : idx e < idx f) (q : idx f < idx g) (t : nearSide e f g) :
    bounds (score 40 e f g) ∨ (e,f,g) ∈ exceptions := by
  have i := all _ (range_key u (Nat.zero_le _))
  have j := List.all_eq_true.mp i _ (range_key v (sorted_key u v p))
  have z : key g ∈ tails (key e) (key f) :=
    List.mem_filter.mpr ⟨range_key w (sorted_key v w q),decide_eq_true t⟩
  have start : topBox (base (key e)) (base (key f)) (base (key g))=true :=
    List.all_eq_true.mp j _ z
  obtain ⟨a0,a1,a2,a3,a4,b1,b2,b3,b4⟩ := ranges u
  obtain ⟨c0,c1,c2,c3,c4,d1,d2,d3,d4⟩ := ranges v
  obtain ⟨e0,e1,e2,e3,e4,f1,f2,f3,f4⟩ := ranges w
  rcases Bool.or_eq_true_iff.mp start with h|h
  · exact Or.inl (tested a0 c0 e0 h)
  rcases Bool.or_eq_true_iff.mp (descend h b1 d1 f1) with h|h
  · exact Or.inl (tested a1 c1 e1 h)
  rcases Bool.or_eq_true_iff.mp (descend h b2 d2 f2) with h|h
  · exact Or.inl (tested a2 c2 e2 h)
  rcases Bool.or_eq_true_iff.mp (descend h b3 d3 f3) with h|h
  · exact Or.inl (tested a3 c3 e3 h)
  rcases Bool.or_eq_true_iff.mp (descend h b4 d4 f4) with h|h
  · exact Or.inl (tested a4 c4 e4 h)
  · exact Or.inr (of_decide_eq_true h)

def more (i j k : ℕ) := ((tails i j).drop k).all (run i j)=true
def rest (i j : ℕ) := ((choices i).drop j).all (fun t => (tails i t).all (run i t))=true

theorem addPart (p : part i j k m=true) (h : more i j (k+m)) : more i j k := by
  unfold more at *
  rw [←List.take_append_drop m ((tails i j).drop k),List.all_append,List.drop_drop]
  exact Bool.and_eq_true_iff.mpr ⟨p,h⟩

theorem addBand (p : band i j m=true) (h : rest i (j+m)) : rest i j := by
  unfold rest at *
  rw [←List.take_append_drop m ((choices i).drop j),List.all_append,List.drop_drop]
  exact Bool.and_eq_true_iff.mpr ⟨p,h⟩

theorem singleBand (pos : ((choices i).drop j).take 1 = [k])
    (p : more i k 0) : band i j 1=true := by
  unfold band
  rw [pos,List.all_cons,List.all_nil,Bool.and_true]
  exact p

#print axioms coverage
end Packed.Fast
