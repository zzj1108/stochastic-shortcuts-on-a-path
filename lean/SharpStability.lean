import Translation
set_option autoImplicit false
namespace Shortcuts
private theorem ref_edge {n : Nat} (q e : Chord n) :
    let d := relax pathDist q.1 q.2
    d e.1 e.2≤1+moveCost e q ∧ d e.2 e.1≤1+moveCost e q := by
  dsimp only
  unfold relax moveCost pathDist;omega

private theorem sharpPoint {n : Nat} (q e f : Chord n) (x y : Fin n) :
    relax pathDist q.1 q.2 x y≤bothDist e f x y+(moveCost e q+moveCost f q) := by
  let d := relax pathDist q.1 q.2
  let g := relax pathDist e.1 e.2
  have tri := (insertExact (pathExact n) q.1 q.2).triangle
  change ∀ x u y,d x y≤d x u+d u y at tri
  have base (i j : Fin n) : d i j≤pathDist i j := Nat.min_le_left _ _
  have ec := ref_edge q e
  have fc := ref_edge q f
  change d e.1 e.2≤_ ∧ d e.2 e.1≤_ at ec
  have oriented (u v : Fin n) (fare : d u v≤1+moveCost f q) :
      d x y≤g x u+1+g v y+(moveCost e q+moveCost f q) := by
    have route := tri x u y;have tail := tri u v y
    have xu := compareSingle e q x u;have vy := compareSingle e q v y
    change d x u≤g x u+_ at xu;change d v y≤g v y+_ at vy
    have l := base x u;have r := base v y
    by_cases xb : g x u=pathDist x u
    · omega
    by_cases yb : g v y=pathDist v y
    · omega
    have A := tri x e.1 y; have B := tri x e.2 y
    have C := tri e.1 e.2 y;have E := tri e.2 e.1 y
    have a := base x e.1;have b := base x e.2;have c := base e.1 y;have h := base e.2 y
    unfold g relax at xb yb ⊢
    omega
  have left := oriented f.1 f.2 fc.1;have right := oriented f.2 f.1 fc.2
  have direct := compareSingle e q x y
  change d x y≤g x y+_ at direct
  change d x y≤min (g x y) (min (g x f.1+1+g f.2 y) (g x f.2+1+g f.1 y))+_
  omega

private theorem listMono {α : Type} (xs : List α) (f g : α → Nat) (h : ∀ x,f x≤g x) :
    (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem listAdd {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih];omega

theorem triangular (n : Nat) : 2*prefixSum n id=n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2*(prefixSum n id+n)=(n+1)*n
    rw [Nat.mul_add,ih,Nat.add_mul,Nat.one_mul]
    cases n with
    | zero => rfl
    | succ n => simp only [Nat.succ_sub_one,Nat.mul_succ];omega

theorem sharp_total {n : Nat} (q e f : Chord n) :
    (profile e f).joint≤chordGain q+(n*(n-1)/2)*(moveCost e q+moveCost f q) := by
  let K := moveCost e q+moveCost f q
  let d := relax pathDist q.1 q.2;let g := bothDist e f
  let δ (x y : Fin n) := if x<y then K else 0
  have row (x : Fin n) :
      ((List.finRange n).map (fun y => if x<y then d x y else 0)).sum ≤
      ((List.finRange n).map (fun y => if x<y then g x y else 0)).sum+((List.finRange n).map (δ x)).sum := by
    rw [←listAdd]; apply listMono
    intro y;by_cases h : x<y <;> simp [h,δ]
    exact sharpPoint q e f x y
  have all := listMono (List.finRange n) _ _ row
  rw [listAdd] at all
  have rows (x : Fin n) : ((List.finRange n).map (δ x)).sum=K*(n-1-x.val) := by
    have eq : δ x=(fun y : Fin n=>K*(if x.val+1≤y.val then 1 else 0)) := by
      funext y; dsimp [δ];change (if x.val<y.val then _ else _)=_;split <;> split <;> simp_all <;> omega
    rw [eq,fin_to_prefix n (fun y=>K*(if x.val+1≤y then 1 else 0)),prefix_scale,prefix_ge]
    congr 1;omega
  simp only [rows] at all
  rw [fin_to_prefix n (fun x=>K*(n-1-x)),prefix_scale] at all
  have rev : prefixSum n (fun x=>n-1-x)=prefixSum n id := prefix_rev n id
  rw [rev] at all
  have ht := triangular n
  have div : prefixSum n id=n*(n-1)/2 := by omega
  rw [div,Nat.mul_comm K] at all
  change total d≤total g+(n*(n-1)/2)*K at all
  change _-total g≤(_-total d)+(n*(n-1)/2)*K;omega

#print axioms sharp_total
end Shortcuts

