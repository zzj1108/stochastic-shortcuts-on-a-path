import Std
set_option autoImplicit false
namespace Blocks
variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
def matrix (a : X → X → Int) (b : X → Y → Int) (c : Y → Y → Int) :
    X ⊕ Y → X ⊕ Y → Int
  | .inl x, .inl z => a x z
  | .inl x, .inr y => b x y
  | .inr y, .inl x => b x y
  | .inr y, .inr z => c y z
def kernel {V : Type} (l : List V) (u v : V → Int) :=
  (l.map (fun i => u i * v i)).sum
def equation {V : Type} [DecidableEq V] (l : List V) (t : V → V → Int) (r : Int) :=
  ∀ x y, kernel l (t x) (t y)+t x y=(if x=y then r else 0)+1

theorem appendSum (a b : List Int) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons x t ih => simp only [List.cons_append,List.sum_cons,ih,Int.add_assoc]
theorem split (l : List X) (m : List Y) (a : X → X → Int)
    (b : X → Y → Int) (c : Y → Y → Int) (r : Int) :
    equation (l.map Sum.inl ++ m.map Sum.inr) (matrix a b c) r ↔
      (∀ x z, kernel l (a x) (a z)+kernel m (b x) (b z)+a x z=(if x=z then r else 0)+1) ∧
      (∀ x y, kernel l (a x) (fun i=>b i y)+kernel m (b x) (c y)+b x y=1) ∧
      (∀ y z, kernel l (fun i=>b i y) (fun i=>b i z)+kernel m (c y) (c z)+c y z=
        (if y=z then r else 0)+1) := by
  constructor
  · intro e
    refine ⟨fun x z => ?_,fun x y => ?_,fun y z => ?_⟩
    · simpa [kernel,appendSum,List.map_map,Function.comp_def,matrix] using e (.inl x) (.inl z)
    · simpa [kernel,appendSum,List.map_map,Function.comp_def,matrix] using e (.inl x) (.inr y)
    · simpa [kernel,appendSum,List.map_map,Function.comp_def,matrix] using e (.inr y) (.inr z)
  · rintro ⟨u,v,w⟩ (x|y) (z|t)
    · simpa [kernel,appendSum,List.map_map,Function.comp_def,matrix] using u x z
    · simpa [kernel,appendSum,List.map_map,Function.comp_def,matrix] using v x t
    · simpa [kernel,appendSum,List.map_map,Function.comp_def,matrix,Int.mul_comm] using v z y
    · simpa [kernel,appendSum,List.map_map,Function.comp_def,matrix] using w y t
#print axioms split
end Blocks
