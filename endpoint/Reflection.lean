import JointGain
set_option autoImplicit false
namespace Shortcuts
def reflStation {n : Nat} (x : Fin n) : Fin n := ⟨n-1-x.val,by have := x.isLt;omega⟩
def reflChord {n : Nat} (e : Chord n) : Chord n := (reflStation e.2,reflStation e.1)

private theorem reflectSum {n : Nat} (f : Fin n → Nat) :
    ((List.finRange n).map (fun x => f (reflStation x))).sum=((List.finRange n).map f).sum := by
  let g (i : Nat) := if h:i<n then f ⟨i,h⟩ else 0
  have a : (fun x : Fin n => g x.val) = f := by funext x; simp [g,x.isLt]
  have b : (fun x : Fin n => g (n-1-x.val)) = (fun x => f (reflStation x)) := by
    funext x; simp [g,(reflStation x).isLt,reflStation,show n-1-x.val<n by have := x.isLt;omega]
  rw [←a] at ⊢
  change ((List.finRange n).map (fun x => g (n-1-x.val))).sum = _
  rw [fin_to_prefix n (fun i => g (n-1-i)),prefix_rev,fin_to_prefix n g]

private theorem sumExchange {α β : Type} (a : List α) (b : List β) (f : α → β → Nat) :
    (a.map (fun x => (b.map (f x)).sum)).sum=(b.map (fun y => (a.map (fun x => f x y)).sum)).sum := by
  have add (F G : β → Nat) :
      (b.map (fun y => F y+G y)).sum=(b.map F).sum+(b.map G).sum := by
    induction b with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  induction a with
  | nil =>
    clear add
    simp only [List.map_nil,List.sum_nil]
    induction b with
    | nil => rfl
    | cons y ys ih => simpa only [List.map_cons,List.sum_cons,Nat.zero_add] using ih
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,add,ih]

theorem total_reflect {n : Nat} (d : Fin n → Fin n → Nat) :
    total (fun x y => d (reflStation y) (reflStation x))=total d := by
  let F (x y : Fin n) := if x<y then d x y else 0
  have pt (x y : Fin n) :
      (if x<y then d (reflStation y) (reflStation x) else 0)=F (reflStation y) (reflStation x) := by
    have hx := x.isLt; have hy := y.isLt
    have eq : reflStation y<reflStation x ↔ x<y := by change n-1-y.val<n-1-x.val ↔ x.val<y.val;omega
    simp [F,eq]
  unfold total; simp only [pt]
  have inner (x : Fin n) := reflectSum (fun y => F y (reflStation x))
  simp only [inner]
  rw [reflectSum (fun x => ((List.finRange n).map (fun y => F y x)).sum)]
  exact sumExchange _ _ (fun x y => F y x)

private theorem flipOnce {n : Nat} (d r : Fin n → Fin n → Nat) (e : Chord n)
    (h : ∀ x y, r x y=d (reflStation y) (reflStation x)) (x y : Fin n) :
    relax r (reflChord e).1 (reflChord e).2 x y = relax d e.1 e.2 (reflStation y) (reflStation x) := by
  have inv (z : Fin n) : reflStation (reflStation z)=z := by
    apply Fin.ext;change n-1-(n-1-z.val)=z.val;have := z.isLt;omega
  simp only [relax,reflChord,h,inv]
  omega

def bothDist {n : Nat} (e f : Chord n) := relax (relax pathDist e.1 e.2) f.1 f.2

theorem joint_reflect {n : Nat} (e f : Chord n) :
    (profile (reflChord e) (reflChord f)).joint=(profile e f).joint := by
  have base (x y : Fin n) : pathDist x y=pathDist (reflStation y) (reflStation x) := by
    dsimp [pathDist,reflStation]; have := x.isLt;have := y.isLt;omega
  have eq : bothDist (reflChord e) (reflChord f) =
      (fun x y => bothDist e f (reflStation y) (reflStation x)) := by
    funext x y
    exact flipOnce _ _ f (flipOnce _ _ e base) x y
  change _-total (bothDist _ _)=_-total (bothDist _ _)
  rw [eq,total_reflect]

theorem joint_swap {n : Nat} (e f : Chord n) : (profile e f).joint=(profile f e).joint := by
  have one := insertExact (insertExact (pathExact n) e.1 e.2) f.1 f.2
  have two := insertExact (insertExact (pathExact n) f.1 f.2) e.1 e.2
  have inc (u v : Chord n) (x y : Fin n) :
      addEdge (addEdge PathAdj u.1 u.2) v.1 v.2 x y →
      addEdge (addEdge PathAdj v.1 v.2) u.1 u.2 x y := by
    unfold addEdge; intro h; rcases h with (h|h)|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have eq : bothDist e f=bothDist f e := by
    funext x y
    apply Nat.le_antisymm
    · exact one.lower ((two.attain x y).mapEdges (inc f e))
    · exact two.lower ((one.attain x y).mapEdges (inc e f))
  change _-total (bothDist _ _)=_-total (bothDist _ _)
  rw [eq]

theorem joint_ge_single {n : Nat} (e f : Chord n) :
    chordGain e ≤ (profile e f).joint := by
  let d := relax pathDist e.1 e.2
  have h := totalShift (bothDist e f) d 0 (fun x y => by
    change min (d x y) _ ≤ d x y+0; omega)
  simp only [Nat.mul_zero,Nat.add_zero] at h
  change _-total d≤_-total (bothDist e f)
  omega

theorem central_reflection {n l m : Nat} (hn : n=2*(l+m+1)) :
    (profile (central l m hn) (shorter l m hn)).joint =
    (profile (central l m hn) (mirrorShort l m hn)).joint := by
  have q : reflChord (central l m hn)=central l m hn := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp [central,reflChord,reflStation] <;> omega
  have u : reflChord (shorter l m hn)=mirrorShort l m hn := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp [shorter,mirrorShort,reflChord,reflStation] <;> omega
  simpa only [q,u] using (joint_reflect (central l m hn) (shorter l m hn)).symm

#print axioms central_reflection
end Shortcuts
