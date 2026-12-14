import RoutePoint
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace PathLaw
open Shortcuts
variable {n : Nat}
def point (a b c d : Fin n) (x y : Nat) :=
  if i : x<n then if j : y<n then joined a b c d ⟨x,i⟩ ⟨y,j⟩ else 0 else 0

private def vs (n : Nat) (f : Fin n → Nat) := ((List.finRange n).map f).sum
private theorem vs_add (f g : Fin n → Nat) :
    vs n (fun i => f i+g i) = vs n f+vs n g := by
  unfold vs
  induction List.finRange n with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];omega

private theorem both_le (a b c d x y : Fin n) :
    bothDist (a,b) (c,d) x y ≤ d1 a b x y ∧
    bothDist (a,b) (c,d) x y ≤ d1 c d x y := by
  have h (x y : Fin n) : d1 a b x y ≤ pathDist x y := Nat.min_le_left _ _
  refine ⟨Nat.min_le_left _ _,?_⟩
  have h₁ := h x y; have h₂ := h x c; have h₃ := h d y
  have h₄ := h x d; have h₅ := h c y
  change min (d1 a b x y) (min (d1 a b x c+1+d1 a b d y)
    (d1 a b x d+1+d1 a b c y)) ≤ min (pathDist x y)
    (min (pathDist x c+1+pathDist d y) (pathDist x d+1+pathDist c y))
  omega

theorem joint_sum (a b c d : Fin n) :
    2*(profile (a,b) (c,d)).joint=(profile (a,b) (c,d)).solo+
      prefixSum n (fun x=>prefixSum n (point a b c d x)) := by
  let one := d1 a b
  let two := d1 c d
  let pair := bothDist (a,b) (c,d)
  let arr := fun (f : Fin n → Fin n → Nat) (i j : Fin n) => if i<j then f i j else 0
  have e (x y : Fin n) : arr one x y+arr two x y =
      arr pair x y+arr pair x y+point a b c d x.val y.val := by
    have k : pair x y≤one x y ∧ pair x y≤two x y := both_le a b c d x y
    simp only [point,dif_pos x.isLt,dif_pos y.isLt,joined]
    change _ = _+(if x<y then one x y+two x y-2*pair x y else 0)
    dsimp only [arr];split <;> omega
  have h : total one+total two=total pair+total pair+prefixSum n (fun x=>prefixSum n (point a b c d x)) := by
    have q : vs n (fun x=>vs n (fun y=>arr one x y+arr two x y)) =
        vs n (fun x=>vs n (fun y=>arr pair x y+arr pair x y+point a b c d x.val y.val)) := by
      simp only [e]
    have eq (f : Nat→Nat) : vs n (fun y=>f y.val) = prefixSum n f := fin_to_prefix n f
    simp only [vs_add,eq] at q
    rw [eq (fun x => prefixSum n (point a b c d x))] at q
    exact q
  have hi (s t : Fin n) : total (d1 s t) ≤ total (@pathDist n) := by
    have e := totalShift (d1 s t) (@pathDist n) 0 (fun i j => Nat.min_le_left _ _)
    simpa using e
  have he : total one≤total (@pathDist n) := hi a b
  have hf : total two≤total (@pathDist n) := hi c d
  change 2*(total (@pathDist n)-total pair)=(total (@pathDist n)-total one)+
    (total (@pathDist n)-total two)+_
  omega
#print axioms joint_sum
end PathLaw
